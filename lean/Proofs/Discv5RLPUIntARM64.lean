import Models.Discv5RLPUIntARM64
import Proofs.Discv5RLPUInt
import Proofs.Discv5StoreBE
import Proofs.Discv5RLPHeaderARM64

set_option linter.unusedSimpArgs false

namespace Discv5.RLPUInt.ARM64

open Arm64 Discv5.Baseline
open Discv5.RLPHeader.ARM64 (add64 sub64 clz_width)

theorem decoded_image : words.map decode = instructions.map some := by decide +kernel

theorem fetch_at {base : Address} {memory : Memory} (loaded : ImageLoaded base memory)
    (i : Fin 21) : (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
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
  simpa [continuation, State.readReg64, Reg.lr] using pres.registers 30#5 (.inr (by decide))

theorem Preserves.length {a b : State} (pres : Preserves a b) : length b = length a := by
  simpa [length, State.readReg64, Reg.x1] using pres.registers 1#5 (.inl rfl)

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
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (i : Fin 21)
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
    (writable : r ≠ 1#5 ∧ r.toNat < 7) : Preserves s (set s r v pc) := by
  refine ⟨rfl, ?_⟩
  intro i untouched
  have notDest : i ≠ r := by
    rintro rfl
    rcases untouched with h | h
    · exact writable.1 h
    · have := writable.2
      omega
  have general : r ≠ 31#5 := fun eq => by subst r; have h := writable.2; contradiction
  simp [set, State.setPC, State.writeReg64, RegFile.read, RegFile.write, notDest, general]

private theorem store_frame (s : State) (byte : BitVec 8) (pc : Address) :
    Preserves s (storePost s byte pc) :=
  (show Preserves s (s.setMem (s.mem.write8 (s.readReg64 .x0) byte)) from
    ⟨rfl, fun _ _ => rfl⟩).trans (set_frame (by decide))

private theorem linear {base : Address} {s : State} (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (i : Fin 21) (r : BitVec 5) (v next : Address) (ok : r ≠ 1#5 ∧ r.toNat < 7)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (plain : observe instructions[i.val]! s = ⟨s.pc, none⟩)
    (exec : (program base).evalInst instructions[i.val]! s = set s r v next) :
    Retires base s [⟨base + BitVec.ofNat 64 (4 * i.val), none⟩] (set s r v next) := by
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
    (i : Fin 21) (source : Reg)
    (instruction : instructions[i.val]! = .str .B8 source (.PostIndex .x0 1))
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (next : Address) (advance : s.pc + 4#64 = next)
    (writable : s.mem.canWrite (s.readReg64 .x0) 1 = true)
    (dst : Address) (dstEq : s.readReg64 .x0 = dst) (value : BitVec 8)
    (valueEq : (s.readReg64 source).truncate 8 = value) :
    Retires base s [⟨base + BitVec.ofNat 64 (4 * i.val), some (dst, value)⟩]
      (storePost s value next) := by
  refine retire_at loaded live i pc ?_ (store_frame _ _ _) ?_ ?_
  · rw [instruction]
    change Access.mk s.pc (some (s.readReg64 .x0, (s.readReg64 source).truncate 8)) = _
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

private theorem code_address {base : Address} (fit : (⟨base,84⟩ : Region).Valid)
    (i : Nat) (small : i < 84) : (⟨base,84⟩ : Region).Contains (base + BitVec.ofNat 64 i) := by
  change base.toNat + 84 ≤ 2^64 at fit
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat + i < 2^64)]
  omega

private theorem image_after_store {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (fit : (⟨base,84⟩ : Region).Valid) (disjoint : ¬ (⟨base,84⟩ : Region).Contains (s.readReg64 .x0))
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
    (live : s.status = .Running) (i : Fin 21) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (next : Address) (plain : observe instructions[i.val]! s = ⟨s.pc, none⟩)
    (exec : (program base).evalInst instructions[i.val]! s = s.setPC next) :
    Retires base s [⟨base + BitVec.ofNat 64 (4 * i.val), none⟩] (s.setPC next) := by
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
    ¬ (⟨base,84⟩ : Region).Contains (p + BitVec.ofNat 64 j)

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

private theorem loop {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (live : s.status = .Running) (fit : (⟨base,84⟩ : Region).Valid) (n : Nat) (bound : n ≤ 8)
    (pc : s.pc = (if n = 0 then base + 80#64 else base + 64#64))
    (count : s.readReg64 .x5 = Discv5.StoreBE.bitCount n)
    (grant : writeLoan base (s.readReg64 .x0) s.mem n) :
    ∃ t, Retires base s (loopTrace base (s.readReg64 .x0) (length s) n) t ∧
      t.pc = continuation s ∧ t.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 n := by
  induction n generalizing s with
  | zero =>
    let t := s.setPC (continuation s)
    have address : s.pc = base + 80#64 := pc
    have endRun : Retires base s [⟨base + 80, none⟩] t :=
      branch loaded live 20 address (continuation s) rfl rfl
    exact ⟨t, endRun, rfl, (BitVec.add_zero _).symm⟩
  | succ n ih =>
    let reduced := Discv5.StoreBE.bitCount n
    let byte := Discv5.StoreBE.byteAt (length s) n
    let p := s.readReg64 .x0
    let s1 := set s 5 reduced (base + 68)
    have headPC : s.pc = base + 64#64 := by simpa using pc
    have dec : Discv5.StoreBE.bitCount (n + 1) - 8#64 = reduced := Discv5.StoreBE.decrement_count n
    have e1 : Retires base s [⟨base + 64, none⟩] s1 := by
      apply linear loaded live 16 5 reduced (base + 68) (by decide) headPC rfl
      change (program base).evalInst (.addSubImm .W64 .SUB .x5 .x5 8 false) s = s1
      have difference := sub64 (s.readReg64 .x5) 8#64
      change (AddWithCarry64 (s.readReg64 .x5) (18446744073709551607#64) true).1 = _ at difference
      change (s.writeReg64 .x5 ((AddWithCarry64 (s.readReg64 .x5) 18446744073709551607#64 true).1)).advancePC = s1
      rw [difference, count, dec]
      unfold s1 set State.advancePC State.setPC
      have pcWith : (s.writeReg64 .x5 reduced).pc = s.pc := rfl
      rw [pcWith, headPC, add_offset base 64 4]
      rfl
    let shifted := length s >>> (reduced.toNat % 64)
    let s2 := set s1 6 shifted (base + 72)
    have p2 : s2.readReg64 .x0 = p := rfl
    have e2 : Retires base s1 [⟨base + 68, none⟩] s2 := by
      apply linear (s := s1) loaded live 17 6 shifted (base + 72) (by decide) rfl rfl
      change (s1.writeReg64 .x6 shifted).advancePC = s2
      unfold s2 set State.advancePC State.setPC
      have atPC : (s1.writeReg64 .x6 shifted).pc = base + 68#64 := rfl
      rw [atPC, add_offset base 68 4]
      rfl
    have value : (s2.readReg64 .x6).truncate 8 = byte := by
      change shifted.truncate 8 = _
      exact Discv5.StoreBE.shifted_byte (length s) n (by omega)
    have permit : s2.mem.canWrite (s2.readReg64 .x0) 1 = true := by
      rw [p2]
      simpa [p] using (grant 0 (by omega)).1
    have disjoint : ¬ (⟨base,84⟩ : Region).Contains (s2.readReg64 .x0) := by
      rw [p2]
      simpa [p] using (grant 0 (by omega)).2
    let s3 := storePost s2 byte (base + 76)
    have e3 : Retires base s2 [⟨base + 72, some (p,byte)⟩] s3 :=
      store_at (s := s2) loaded live 18 .x6 rfl rfl (base + 76) (add_offset base 72 4) permit p p2 byte value
    have loaded3 := image_after_store (s := s2) loaded fit disjoint byte (base + 76)
    have g3 : s3.readReg64 .x5 = reduced := rfl
    have pc3 : s3.pc = base + 76#64 := rfl
    let next := if n = 0 then base + 80#64 else base + 64#64
    let s4 := s3.setPC next
    have e4 : Retires base s3 [⟨base + 76, none⟩] s4 := by
      apply branch (s := s3) loaded3 live 19 rfl next rfl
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
    obtain ⟨t, tail, ret, out⟩ := ih (s := s4) loaded3 live (by omega) rfl g3 w4
    have len := all.preserves.length
    rw [ptr, len] at tail
    refine ⟨t, all.trans tail, ret.trans all.preserves.link, ?_⟩
    rw [out, ptr, add_offset p 1 n, Nat.add_comm]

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



private theorem branch_zero {s : State} (entry : Entry s) :
    Retires s.pc s (noWrite s.pc [0])
      (s.setPC (if length s = 0#64 then s.pc + 4#64 else s.pc + 16#64)) := by
  let u := s.setPC (if length s = 0#64 then s.pc + 4#64 else s.pc + 16#64)
  have run : Retires s.pc s [⟨s.pc + BitVec.ofNat 64 0, none⟩] u := by
    apply branch entry.loaded entry.running 0 (BitVec.add_zero _).symm _ rfl
    change (if (length s == 0#64) != true then s.setPC (s.pc + 16#64) else s.advancePC) = u
    by_cases zero : length s = 0#64 <;> simp [u, zero, State.advancePC, State.setPC]
  exact run

private theorem unsigned_carry (a : BitVec 64) :
    (AddWithCarry64 a (~~~(128#64)) true).2.c = decide (128 ≤ a.toNat) := by
  let sum := 1#65 + ((~~~(128#64)).setWidth 65 + a.setWidth 65)
  have bound := a.isLt
  have total : sum.toNat = 2^64 - 128 + a.toNat := by
    change (1#65 + ((~~~(128#64)).setWidth 65 + a.setWidth 65)).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65)]
    change (1 + ((2^64 - 129 + a.toNat) % 2^65)) % 2^65 = _
    rw [Nat.mod_eq_of_lt (by omega : 2^64 - 129 + a.toNat < 2^65),
      Nat.mod_eq_of_lt (by omega : 1 + (2^64 - 129 + a.toNat) < 2^65)]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, total]
  by_cases h : 128 ≤ a.toNat
  · have ok : 2 ^ (65-1) ≤ 2^64 - 128 + a.toNat := by omega
    simp [h, ok]
  · have notOK : ¬ 2 ^ (65-1) ≤ 2^64 - 128 + a.toNat := by omega
    simp [h, notOK]

private theorem compare_branch {s u : State} (entry : Entry s) (head : Retires s.pc s (noWrite s.pc [0]) u)
    (pc : u.pc = s.pc + 16#64) (m : u.mem = s.mem) :
    ∃ t, Retires s.pc s (noWrite s.pc [0,16,20]) t ∧
      t.pc = (if (length s).toNat < 128 then s.pc + 24#64 else s.pc + 32#64) ∧
      t.mem = s.mem ∧ t.readReg64 .x0 = u.readReg64 .x0 := by
  let base := s.pc
  let flags := (AddWithCarry64 (length s) (~~~(128#64)) true).2
  let v := (u.setPState flags).setPC (base + 20)
  let t := v.setPC (if (length s).toNat < 128 then base + 24#64 else base + 32#64)
  have live := head.preserves.running entry.running
  have loaded := m ▸ entry.loaded
  have eqLength := head.preserves.length
  have cmp : Retires base u [⟨base + 16, none⟩] v := by
    refine retire_at loaded live 4 pc (by change Access.mk u.pc none = _; rw [pc]; rfl) ⟨rfl, fun _ _ => rfl⟩ rfl ?_
    change ((u.setPState (AddWithCarry64 (length u) (~~~(128#64)) true).2).advancePC) = _
    rw [eqLength]
    unfold v State.advancePC State.setPC
    change _ = _
    have watched : (u.setPState flags).pc = u.pc := rfl
    rw [watched, pc, add_offset base 16 4]
    rfl
  have br : Retires base v [⟨base + 20, none⟩] t := by
    apply branch (s := v) loaded live 5 rfl _ rfl
    change (if flags.c then v.setPC (v.pc + 12#64) else v.advancePC) = t
    have h : flags.c = decide (128 ≤ (length s).toNat) := unsigned_carry _
    have cur : v.pc = base + 20#64 := rfl
    rw [h]
    by_cases small : (length s).toNat < 128
    · simp [small, Nat.not_le.mpr small, t, cur, State.advancePC, State.setPC, BitVec.add_assoc]
    · simp [small, Nat.le_of_not_gt small, t, cur, State.advancePC, State.setPC, BitVec.add_assoc]
  exact ⟨t, head.trans (cmp.trans br), rfl, m, rfl⟩

private theorem one_byte {s u : State} (entry : Entry s) {trace : List Access}
    (lead : Retires s.pc s trace u) (mem : u.mem = s.mem) (ptr : u.readReg64 .x0 = s.readReg64 .x0)
    (slot retSlot : Fin 21) (reg : Reg) (inst : instructions[slot.val]! = .str .B8 reg (.PostIndex .x0 1))
    (retInst : instructions[retSlot.val]! = .ret .lr)
    (pc : u.pc = s.pc + BitVec.ofNat 64 (4 * slot.val))
    (next : u.pc + 4#64 = s.pc + BitVec.ofNat 64 (4 * retSlot.val))
    (byteOk : (u.readReg64 reg).truncate 8 = prefixByte (length s))
    (one : (output s).size = 1) :
    ∃ t, Retires s.pc s (trace ++ [⟨s.pc + BitVec.ofNat 64 (4 * slot.val),
      some (s.readReg64 .x0, prefixByte (length s))⟩, ⟨s.pc + BitVec.ofNat 64 (4 * retSlot.val), none⟩]) t ∧
      t.pc = continuation s ∧ t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (output s).size := by
  let base := s.pc
  let byte := prefixByte (length s)
  let addr := s.readReg64 .x0
  let nextPC := base + BitVec.ofNat 64 (4 * retSlot.val)
  let v := storePost u byte nextPC
  have grant := entry_loan entry
  have first : s.mem.canWrite addr 1 = true ∧ ¬ (code s).Contains addr := by
    simpa [addr, output] using grant 0 (by rw [one]; decide)
  have live := lead.preserves.running entry.running
  have loaded := (mem ▸ entry.loaded : ImageLoaded base u.mem)
  have e1 : Retires base u [⟨base + BitVec.ofNat 64 (4 * slot.val), some (addr, byte)⟩] v :=
    store_at loaded live slot reg inst pc nextPC next (by rw [mem, ptr]; exact first.1) addr ptr byte byteOk
  let t := v.setPC (continuation s)
  have same := (lead.trans e1).preserves.link
  have e2 : Retires base v [⟨nextPC, none⟩] t := by
    apply branch (s := v) (image_after_store loaded entry.codeExtent (by rw [ptr]; exact first.2) _ _) live
      retSlot rfl (continuation s)
    · rw [retInst]; rfl
    · rw [retInst]
      change v.setPC (continuation v) = t
      rw [same]
  exact ⟨t, lead.trans (e1.trans e2), rfl, by
    change u.readReg64 .x0 + 1#64 = _
    rw [ptr, one]
    rfl⟩

private theorem zero_path {s : State} (entry : Entry s) (zero : length s = 0#64) :
    ∃ t, Retires s.pc s (callTrace s) t ∧ t.pc = continuation s ∧
      t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (output s).size := by
  let base := s.pc
  let u := s.setPC (base + 4#64)
  have lead : Retires base s (noWrite base [0]) u := by simpa [u, zero, base] using branch_zero entry
  let v := set u 2 128#64 (base + 8)
  have move : Retires base u [⟨base + 4, none⟩] v := by
    apply linear (s := u) entry.loaded entry.running 1 2 128#64 (base + 8) (by decide) rfl rfl
    change (u.writeReg64 .x2 128#64).advancePC = v
    exact set_of_pc _ _ _ _ (add_offset base 4 4)
  have total := lead.trans move
  have one : (output s).size = 1 := by
    change (reference (length s)).length = _
    rw [zero]
    rfl
  obtain ⟨t, run, ret, out⟩ := one_byte entry total rfl rfl 2 3 .x2 rfl rfl rfl (add_offset base 8 4)
    (by change 0x80#8 = prefixByte (length s); simp [prefixByte, zero]) one
  exact ⟨t, by simpa [callTrace, zero, noWrite, base] using run, ret, out⟩

private theorem literal_path {s u : State} (entry : Entry s)
    (lead : Retires s.pc s (noWrite s.pc [0,16,20]) u) (pc : u.pc = s.pc + 24#64)
    (mem : u.mem = s.mem) (ptr : u.readReg64 .x0 = s.readReg64 .x0)
    (nonzero : length s ≠ 0#64) (small : (length s).toNat < 128) :
    ∃ t, Retires s.pc s (callTrace s) t ∧ t.pc = continuation s ∧
      t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (output s).size := by
  have one : (output s).size = 1 := by
    change (reference (length s)).length = _
    rw [reference_length, if_pos small]
  have byte : (u.readReg64 .x1).truncate 8 = prefixByte (length s) := by
    change (length u).truncate 8 = _
    simp [lead.preserves.length, prefixByte, nonzero, small]
  obtain ⟨t, run, ret, value⟩ := one_byte entry lead mem ptr 6 7 .x1 rfl rfl pc
    (by rw [pc]; exact add_offset s.pc 24 4) byte one
  exact ⟨t, by simpa [callTrace, nonzero, small, noWrite] using run, ret, value⟩

private theorem long_init {s u : State} (entry : Entry s) (lead : Retires s.pc s (noWrite s.pc [0,16,20]) u)
    (upc : u.pc = s.pc + 32#64) (ptr : u.readReg64 .x0 = s.readReg64 .x0) (mem : u.mem = s.mem) :
    ∃ t, Retires s.pc u (noWrite s.pc [32,36,40,44,48,52]) t ∧ t.pc = s.pc + 56#64 ∧
      t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 .x3 = BitVec.ofNat 64 (lengthBytes (length s)) + 128#64 ∧
      t.readReg64 .x4 = BitVec.ofNat 64 (lengthBytes (length s)) := by
  let base := s.pc
  let l := length s
  let bitlen := Discv5.LogDistance.bitLength l
  let zeros := BitVec.ofNat 64 (countLeadingZeros l)
  let rounded := BitVec.ofNat 64 (bitlen + 7)
  let needed := BitVec.ofNat 64 (lengthBytes l)
  let u1 := set u 3 zeros (base + 36)
  have live := lead.preserves.running entry.running
  have loaded : ImageLoaded base u.mem := mem ▸ entry.loaded
  have e1 : Retires base u [⟨base + 32, none⟩] u1 := by
    apply linear loaded live 8 3 zeros (base + 36) (by decide) upc rfl
    have lu : u.readReg64 .x1 = l := lead.preserves.length
    change (u.writeReg64 .x3 (BitVec.ofNat 64 (countLeadingZeros (u.readReg64 .x1)))).advancePC = u1
    rw [lu]
    exact set_of_pc _ _ _ _ (by rw [upc]; exact add_offset base 32 4)
  let u2 := set u1 4 64 (base + 40)
  have e2 : Retires base u1 [⟨base + 36, none⟩] u2 := by
    apply linear (s := u1) loaded live 9 4 64 (base + 40) (by decide) rfl rfl
    exact set_of_pc _ _ _ _ (add_offset base 36 4)
  let u3 := set u2 4 (BitVec.ofNat 64 bitlen) (base + 44)
  have bound : bitlen ≤ 64 := Discv5.LogDistance.bitLength_bound l 64
  have e3 : Retires base u2 [⟨base + 40, none⟩] u3 := by
    apply linear (s := u2) loaded live 10 4 (BitVec.ofNat 64 bitlen) (base + 44) (by decide) rfl rfl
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
    exact set_of_pc _ _ _ _ (add_offset base 40 4)
  let u4 := set u3 4 rounded (base + 48)
  have e4 : Retires base u3 [⟨base + 44, none⟩] u4 := by
    apply linear (s := u3) loaded live 11 4 rounded (base + 48) (by decide) rfl rfl
    have eq := plus_imm base u3 4 4 7 (base + 48) (add_offset base 44 4)
    change (program base).evalInst (.addSubImm .W64 .ADD .x4 .x4 7 false) u3 =
      set u3 4 (BitVec.ofNat 64 bitlen + BitVec.ofNat 64 7) (base + 48) at eq
    rw [← BitVec.ofNat_add] at eq
    exact eq
  let u5 := set u4 4 needed (base + 52)
  have e5 : Retires base u4 [⟨base + 48, none⟩] u5 := by
    apply linear (s := u4) loaded live 12 4 needed (base + 52) (by decide) rfl rfl
    have shift : rounded >>> 3 = needed := by
      apply BitVec.eq_of_toNat_eq
      simp only [rounded, needed, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show bitlen + 7 < 2^64 by omega),
        Nat.mod_eq_of_lt (show lengthBytes l < 2^64 by have := lengthBytes_bound l; omega),
        Nat.shiftRight_eq_div_pow]
      rfl
    change (u4.writeReg64 .x4 (rounded >>> 3)).advancePC = u5
    rw [shift]
    exact set_of_pc _ _ _ _ (add_offset base 48 4)
  let t := set u5 3 (needed + 128#64) (base + 56)
  have e6 : Retires base u5 [⟨base + 52, none⟩] t := by
    apply linear (s := u5) loaded live 13 3 (needed + 128#64) (base + 56) (by decide) rfl rfl
    exact plus_imm base u5 3 4 128 (base + 56) (add_offset base 52 4)
  exact ⟨t, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), rfl, mem, ptr, rfl, rfl⟩

private theorem prefix_large {value : BitVec 64} (large : ¬value.toNat < 128) :
    (BitVec.ofNat 64 (lengthBytes value) + 128#64).truncate 8 = prefixByte value := by
  have nz : value ≠ 0#64 := fun eq => by rw [eq] at large; exact large (by decide)
  unfold prefixByte
  rw [if_neg nz, if_neg large, BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide),
    BitVec.setWidth_ofNat_of_le (by decide), BitVec.ofNat_add, BitVec.add_comm]
  rfl

private theorem long {s u : State} (entry : Entry s) (lead : Retires s.pc s (noWrite s.pc [0,16,20]) u)
    (upc : u.pc = s.pc + 32#64) (ptrU : u.readReg64 .x0 = s.readReg64 .x0) (mem : u.mem = s.mem)
    (nonzero : length s ≠ 0#64) (large : ¬ (length s).toNat < 128) :
    ∃ t, Retires s.pc s (callTrace s) t ∧ t.pc = continuation s ∧
      t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (output s).size := by
  let base := s.pc
  let n := lengthBytes (length s)
  let p := s.readReg64 .x0
  let byte := prefixByte (length s)
  obtain ⟨v, init, atPC, vmem, ptr, tagv, sizev⟩ := long_init entry lead upc ptrU mem
  have size : (output s).size = n + 1 := by
    change (reference (length s)).length = _
    simp [reference_length, large, n]
  have grant : writeLoan base p s.mem (n + 1) := by
    have e := entry_loan entry
    rw [size] at e
    exact e
  have livev := (lead.trans init).preserves.running entry.running
  have loadedv : ImageLoaded base v.mem := vmem ▸ entry.loaded
  have initialGrant : v.mem.canWrite (v.readReg64 .x0) 1 = true ∧
      ¬ (code s).Contains (v.readReg64 .x0) := by
    rw [ptr, vmem]
    simpa [p] using grant 0 (by omega)
  let v1 := storePost v byte (base + 60)
  have e1 : Retires base v [⟨base + 56, some (p,byte)⟩] v1 := by
    apply store_at loadedv livev 14 .x3 rfl atPC (base + 60) (by rw [atPC]; exact add_offset base 56 4)
      initialGrant.1 p ptr byte
    rw [tagv]
    exact prefix_large large
  have loaded1 := image_after_store loadedv entry.codeExtent initialGrant.2 byte (base + 60)
  let v2 := set v1 5 (Discv5.StoreBE.bitCount n) (base + 64)
  have e2 : Retires base v1 [⟨base + 60, none⟩] v2 := by
    apply linear (s := v1) loaded1 livev 15 5 (Discv5.StoreBE.bitCount n) (base + 64) (by decide) rfl rfl
    have v1size : v1.readReg64 .x4 = BitVec.ofNat 64 n := sizev
    change (v1.writeReg64 .x5 ((v1.readReg64 .x4) <<< 3)).advancePC = v2
    rw [v1size, Discv5.StoreBE.initial_count]
    have ofNat : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by have := lengthBytes_bound (length s); omega)
    rw [ofNat]
    exact set_of_pc _ _ _ _ (add_offset base 60 4)
  have run := lead.trans (init.trans (e1.trans e2))
  have shifted : v2.readReg64 .x0 = p + 1#64 := by change v.readReg64 .x0 + 1#64 = _; rw [ptr]
  have loan : writeLoan base (v2.readReg64 .x0) v2.mem n := by
    rw [shifted]
    have tail := loan_tail (s := v) (byte := byte) (next := base + 60) (by rw [ptr, vmem]; exact grant)
    rw [ptr] at tail
    exact tail
  have someByte : n ≠ 0 := by have h := lengthBytes_positive (length s) (by omega); omega
  obtain ⟨t, tail, ret, out⟩ := loop (s := v2) loaded1 livev entry.codeExtent n
    (lengthBytes_bound _) (by simp [someByte, v2]) rfl loan
  rw [shifted, run.preserves.length] at tail
  refine ⟨t, ?_, ret.trans run.preserves.link, ?_⟩
  · simpa [callTrace, nonzero, large, p, n, byte, base, List.append_assoc] using run.trans tail
  · rw [out, shifted, size, add_offset p 1 n, Nat.add_comm]
    rfl

theorem replay {s : State} (entry : Entry s) :
    ∃ t, Retires s.pc s (callTrace s) t ∧ t.pc = continuation s ∧
      t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (output s).size := by
  by_cases zero : length s = 0#64
  · exact zero_path entry zero
  · let u := s.setPC (s.pc + 16#64)
    have first : Retires s.pc s (noWrite s.pc [0]) u := by simpa [zero, u] using branch_zero entry
    obtain ⟨mid, run, pc, mem, ptr⟩ := compare_branch entry first rfl rfl
    by_cases small : (length s).toNat < 128
    · exact literal_path entry run (by simpa [small] using pc) mem ptr zero small
    · exact long entry run (by simpa [small] using pc) ptr mem zero small

end Discv5.RLPUInt.ARM64
