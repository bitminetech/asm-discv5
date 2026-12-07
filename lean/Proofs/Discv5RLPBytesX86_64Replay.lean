import Proofs.Discv5RLPBytesX86_64

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

namespace Discv5.RLPBytes.X86_64

open X86 Discv5.Baseline
open Discv5.StoreBE (bitCount)
open Discv5.LogDistance (bitLength)

private theorem fetch_at {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (i : Fin 34) (ip : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    fetch base s = some instructions[i.val]! := by
  have within : offsets[i.val]! < 2^64 :=
    (show ∀ j : Fin 34, offsets[j.val]! < 2^64 from by decide +kernel) i
  have diff : s.rip - base = BitVec.ofNat 64 offsets[i.val]! := by
    rw [ip, BitVec.add_comm, BitVec.add_sub_cancel]
  unfold fetch
  rw [loaded, diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  have commutes := congrArg (fun xs : List (Option Instr) => xs[i.val]!) decoded_image
  simpa [getElem!_pos, show i.val < offsets.length from i.isLt,
    show i.val < instructions.length from i.isLt] using commutes

theorem Retires.trans {base : Address} {a b c : Cpu} {xs ys : List Access}
    (first : Retires base a xs b) (second : Retires base b ys c) : Retires base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next i live fetched member step frame memory tail ih =>
    exact .next i live fetched member step frame memory (ih second)

theorem Retires.frame {base : Address} {a b : Cpu} {xs : List Access}
    (run : Retires base a xs b) : protectedState a = protectedState b := by
  induction run with
  | done => rfl
  | next _ _ _ _ _ frame _ _ ih => exact frame.trans ih

theorem Retires.memory {base : Address} {a b : Cpu} {xs : List Access}
    (run : Retires base a xs b) : b.mem = xs.foldl applyWrite a.mem := by
  induction run with
  | done => rfl
  | next _ _ _ _ _ _ write _ ih => simp only [List.foldl_cons, ih, write]

private theorem retire {base : Address} {s : Cpu} {event : Access} {regs : Regs} {ip : Address} {m : Mem}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 34)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (obs : observe instructions[i.val]! s = event)
    (effect : Effect s (step instructions[i.val]! s) regs ip m) (mem : m = applyWrite s.mem event) :
    Retires base s [event] (step instructions[i.val]! s) := by
  have member : instructions[i.val]! ∈ instructions := by
    rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
    exact List.getElem_mem i.isLt
  rw [← obs] at mem ⊢
  exact .next _ live (fetch_at loaded i pc) member rfl effect.frame (effect.memory.trans mem) (.done _)

private theorem retire_plain {base : Address} {s : Cpu} {regs : Regs} {ip : Address}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 34)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (plainInsn : observe instructions[i.val]! s = ⟨s.rip, instructions[i.val]!.len, none, none⟩)
    (effect : Effect s (step instructions[i.val]! s) regs ip s.mem) :
    Retires base s [plain base offsets[i.val]! instructions[i.val]!.len] (step instructions[i.val]! s) :=
  retire loaded live i pc (plainInsn.trans (by rw [pc]; rfl)) effect rfl

private theorem retire_store {base : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 34) (r : GPR) (width : Nat)
    (instr : instructions[i.val]! = ⟨.mov .b outputOperand (.reg r), width⟩)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) (p : Address) (byte : BitVec 8)
    (dest : s.regs.rdi = p) (value : (s.regs.get r).setWidth 8 = byte) :
    Retires base s [written base offsets[i.val]! width p byte] (step instructions[i.val]! s) := by
  have e : Effect s (step instructions[i.val]! s) s.regs (s.rip + BitVec.ofNat 64 width)
      (s.mem.write s.regs.rdi ((s.regs.get r).setWidth 8)) := by rw [instr]; exact store s live r width
  refine retire loaded live i pc ?_ e ?_
  · rw [instr]
    simp [observe, outputOperand, Ea.addr, Ea.offset, Regs.get, written, pc, ← dest, ← value]
  · simp [applyWrite, written, dest, value]

private theorem retire_return {base : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 34)
    (instr : instructions[i.val]! = ⟨.ret, 1⟩) (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (stack : Address) (sp : s.regs.rsp = stack) (target : canonical (continuation s) = true) :
    Retires base s [returned base offsets[i.val]! stack] (step instructions[i.val]! s) := by
  have eff : Effect s (step instructions[i.val]! s) {s.regs with rsp := s.regs.rsp + 8}
      (continuation s) s.mem := by rw [instr]; exact return_step s live target
  apply retire loaded live i pc _ eff rfl
  rw [instr]
  simp [returned, pc, observe, sp]

private theorem add_offset (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The caller's output cannot touch a fetched byte or the live return slot. -/
structure Separation (base stack p : Address) (n : Nat) : Prop where
  code : ∀ i < n, ∀ j < 109, base + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 i
  stackSlot : ∀ i < n, ∀ j < 8, stack + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 i

private theorem Separation.tail {base stack p : Address} {n : Nat}
    (grant : Separation base stack p (n + 1)) : Separation base stack (p + 1#64) n := by
  constructor
  · intro i hi j hj
    rw [add_offset p 1 i]
    exact grant.code (1 + i) (by omega) j hj
  · intro i hi j hj
    rw [add_offset p 1 i]
    exact grant.stackSlot (1 + i) (by omega) j hj

private theorem stable_code {base ptr : Address} {m : Mem} (loaded : ImageLoaded base m)
    (apart : ∀ j < 109, base + BitVec.ofNat 64 j ≠ ptr) (byte : BitVec 8) :
    ImageLoaded base (m.write ptr byte) := by
  unfold ImageLoaded memoryImage at *
  rw [← loaded]
  apply List.map_congr_left
  intro i member
  have valid := List.mem_range.mp member
  rw [Mem.read_write_ne _ _ _ _ (apart i valid)]

private theorem stable_read (m : Mem) (pointer address : Address) (byte : BitVec 8) (n : Nat)
    (apart : ∀ j < n, address + BitVec.ofNat 64 j ≠ pointer) :
    (m.write pointer byte).readN address n = m.readN address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have tail (j : Nat) (hj : j < n) : address + 1#64 + BitVec.ofNat 64 j ≠ pointer := by
      rw [add_offset address 1 j]
      exact apart (1 + j) (by omega)
    have front : address ≠ pointer := by simpa using apart 0 (by omega)
    simp only [Mem.readN, Mem.read_write_ne _ _ _ _ front]
    exact congrArg (fun word : Address => (word <<< 8) ||| (m.read address).setWidth 64)
      (ih (address + 1#64) tail)

private theorem round {base : Address} {s : Cpu} {n : Nat} (bound : n < 8)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (atPC : s.rip = base + 77#64)
    (count : s.regs.rcx = bitCount (n + 1)) (back : canonical (base + 77#64) = true)
    (apart : ∀ j < 109, base + BitVec.ofNat 64 j ≠ s.regs.rdi) :
    ∃ t, Retires base s
      [plain base 77 4, plain base 81 3, plain base 84 3,
       written base 87 2 s.regs.rdi (Discv5.StoreBE.byteAt s.regs.rdx n), plain base 89 3,
       plain base 92 3, plain base 95 2] t ∧
      t.regs.rdi = s.regs.rdi + 1#64 ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rdx = s.regs.rdx ∧ t.regs.r9 = s.regs.r9 ∧
      t.regs.rcx = bitCount n ∧ t.mem = s.mem.write s.regs.rdi (Discv5.StoreBE.byteAt s.regs.rdx n) ∧
      t.rip = (if n = 0 then base + 97#64 else base + 77#64) := by
  let s1 := step instructions[22]! s
  have e1 := decrement s live
  have p1 : s1.rip = base + 81 := by rw [show s1.rip = _ from e1.ipEq, atPC]; exact add_offset base 77 4
  have g1 : s1.regs = {s.regs with rcx := bitCount n} := by
    have d : bitCount (n+1) - 8#64 = bitCount n := Discv5.StoreBE.decrement_count n
    simpa [count, d] using e1.regsEq
  have live1 := e1.live live
  have m1 : s1.mem = s.mem := e1.memory
  have r1 : Retires base s [plain base 77 4] s1 :=
    retire_plain loaded live 22 atPC rfl e1
  let s2 := step instructions[23]! s1
  have e2 := move_length s1 live1
  have p2 : s2.rip = base + 84 := by rw [show s2.rip = _ from e2.ipEq, p1]; exact add_offset base 81 3
  have g2 : s2.regs = {s.regs with rcx := bitCount n, rax := s.regs.rdx} := by simpa [g1] using e2.regsEq
  have live2 := e2.live live1
  have m2 : s2.mem = s.mem := e2.memory.trans m1
  have r2 : Retires base s1 [plain base 81 3] s2 :=
    retire_plain (m1 ▸ loaded) live1 23 p1 rfl e2
  let s3 := step instructions[24]! s2
  have e3 := shift_data s2 live2
  have p3 : s3.rip = base + 87 := by rw [show s3.rip = _ from e3.ipEq, p2]; exact add_offset base 84 3
  have g3 : s3.regs = {s.regs with rcx := bitCount n, rax := s.regs.rdx >>> ((bitCount n).toNat % 64)} := by simpa [g2] using e3.regsEq
  have live3 := e3.live live2
  have m3 : s3.mem = s.mem := e3.memory.trans m2
  have r3 : Retires base s2 [plain base 84 3] s3 :=
    retire_plain (m2 ▸ loaded) live2 24 p2 rfl e3
  let octet := Discv5.StoreBE.byteAt s.regs.rdx n
  have dest : s3.regs.rdi = s.regs.rdi := by rw [g3]
  have byte : (s3.regs.get .rax).setWidth 8 = octet := by
    rw [show s3.regs.get .rax = s3.regs.rax from rfl, g3]
    exact Discv5.StoreBE.shifted_byte _ _ bound
  let s4 := step instructions[25]! s3
  have e4 : Effect s3 s4 s3.regs (s3.rip + 2)
      (s3.mem.write s3.regs.rdi ((s3.regs.get .rax).setWidth 8)) := store s3 live3 .rax 2
  have p4 : s4.rip = base + 89 := by rw [e4.ipEq, p3]; exact add_offset base 87 2
  have live4 := e4.live live3
  have m4 : s4.mem = s.mem.write s.regs.rdi octet := by rw [e4.memory, dest, byte, m3]
  have r4 : Retires base s3 [written base 87 2 s.regs.rdi octet] s4 :=
    retire_store (m3 ▸ loaded) live3 25 .rax 2 rfl p3 s.regs.rdi octet dest byte
  have loaded4 : ImageLoaded base s4.mem := by rw [m4]; exact stable_code loaded apart octet
  let s5 := step instructions[26]! s4
  have e5 : Effect s4 s5 {s4.regs with rdi := s4.regs.rdi + 1} (s4.rip + 3) s4.mem := increment s4 live4
  have p5 : s5.rip = base + 92 := by rw [e5.ipEq, p4]; exact add_offset base 89 3
  have live5 := e5.live live4
  have r5 : Retires base s4 [plain base 89 3] s5 :=
    retire_plain loaded4 live4 26 p4 rfl e5
  have g5 : s5.regs = {s.regs with rcx := bitCount n, rdi := s.regs.rdi + 1, rax := s.regs.rdx >>> ((bitCount n).toNat % 64)} := by simpa [e4.regsEq, g3] using e5.regsEq
  let s6 := step instructions[27]! s5
  obtain ⟨e6, zf⟩ := test s5 live5
  have p6 : s6.rip = base + 95 := by rw [show s6.rip = _ from e6.ipEq, p5]; exact add_offset base 92 3
  have live6 := e6.live live5
  have m5 : s5.mem = s4.mem := e5.memory
  have m6 : s6.mem = s4.mem := e6.memory.trans m5
  have r6 : Retires base s5 [plain base 92 3] s6 :=
    retire_plain (m5 ▸ loaded4) live5 27 p5 rfl e6
  let t := step instructions[28]! s6
  have can : canonical (s6.rip + 18446744073709551598#64) = true := by
    rw [p6, BitVec.add_assoc]
    exact back
  have e7 := branch_back s6 live6 can
  have r7 : Retires base s6 [plain base 95 2] t :=
    retire_plain (m6 ▸ loaded4) live6 28 p6 rfl e7
  have gt := e7.regsEq.trans (e6.regsEq.trans g5)
  refine ⟨t, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7))))),
    congrArg Regs.rdi gt, ?_, ?_, ?_, congrArg Regs.rcx gt, e7.memory.trans (m6.trans m4), ?_⟩
  · rw [gt]
  · rw [gt]
  · rw [gt]
  · change s6.flags.zf = _ at zf
    rw [e7.ipEq, p6, zf, g5]
    have zero := Discv5.StoreBE.count_zero_iff n (by omega)
    by_cases h : n = 0
    · simp [h, zero.mpr h, BitVec.add_assoc, bitCount]
    · have nz : bitCount n ≠ 0#64 := fun eq => h (zero.mp eq)
      simp [h, nz, BitVec.add_assoc]

private theorem pointer_return {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 105#64) (target : canonical (continuation s) = true) :
    ∃ t, Retires base s [plain base 105 3, returned base 108 s.regs.rsp] t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = s.regs.rdi := by
  let s1 := step instructions[32]! s
  have e1 := final_pointer s live
  have p1 : s1.rip = base + 108 := by rw [show s1.rip = _ from e1.ipEq, pc]; exact add_offset base 105 3
  have g1 : s1.regs = {s.regs with rax := s.regs.rdi} := e1.regsEq
  have m1 : s1.mem = s.mem := e1.memory
  have r1 : Retires base s [plain base 105 3] s1 := retire_plain loaded live 32 pc rfl e1
  have same : continuation s1 = continuation s := by simp [continuation, m1, g1]
  let t := step instructions[33]! s1
  have e2 : Effect s1 t {s1.regs with rsp := s1.regs.rsp + 8} (continuation s1) s1.mem :=
    return_step _ (e1.live live) (by rw [same]; exact target)
  have stack : s1.regs.rsp = s.regs.rsp := by rw [g1]
  have r2 : Retires base s1 [returned base 108 s.regs.rsp] t :=
    retire_return (m1 ▸ loaded) (e1.live live) 33 rfl p1 s.regs.rsp stack (by rw [same]; exact target)
  exact ⟨t, r1.trans r2, e2.ipEq.trans same, by rw [e2.regsEq, g1] <;> rfl, by rw [e2.regsEq, g1] <;> rfl⟩

private theorem long_setup {s : Cpu} {base : Address} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 45#64) (large : ¬s.regs.rdx.toNat ≤ 55) :
    ∃ t, Retires base s [plain base 45 4, plain base 49 4, plain base 53 4, plain base 57 7] t ∧
      t.rip = base + 64#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rdx = s.regs.rdx ∧ t.regs.r9 = s.regs.r9 ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r8 = BitVec.ofNat 64 (lengthBytes s.regs.rdx) ∧
      (t.regs.rax.setWidth 8) = Discv5.RLPHeader.prefixByte s.regs.rdx 0x80#64 := by
  let blen := bitLength s.regs.rdx
  let bytes := lengthBytes s.regs.rdx
  let u1 := step instructions[15]! s
  have nz : s.regs.rdx ≠ 0#64 := fun h => by rw [h] at large; exact large (by decide)
  have e1 := bit_scan s live nz
  have g1 : u1.regs = {s.regs with rcx := BitVec.ofNat 64 (blen - 1)} := e1.regsEq
  have p1 : u1.rip = base + 49 := by rw [show u1.rip = _ from e1.ipEq, pc]; exact add_offset base 45 4
  have live1 := e1.live live
  have m1 : u1.mem = s.mem := e1.memory
  have r1 : Retires base s [plain base 45 4] u1 := retire_plain loaded live 15 pc rfl e1
  let u2 := step instructions[16]! u1
  have e2 := width_sum u1 live1
  have p2 : u2.rip = base + 53 := by rw [show u2.rip = _ from e2.ipEq, p1]; exact add_offset base 49 4
  have arithmetic : BitVec.ofNat 64 (blen - 1) + 8#64 = BitVec.ofNat 64 (blen + 7) := by
    change BitVec.ofNat 64 (blen - 1) + BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_add]
    have nonzero : blen ≠ 0 := fun h => nz ((Discv5.LogDistance.bitLength_zero_iff _).mp h)
    exact congrArg (BitVec.ofNat 64) (by omega)
  have g2 : u2.regs = {s.regs with rcx := BitVec.ofNat 64 (blen - 1), r8 := BitVec.ofNat 64 (blen + 7)} := by
    simpa [g1, arithmetic] using e2.regsEq
  have live2 := e2.live live1
  have m2 : u2.mem = s.mem := e2.memory.trans m1
  have r2 : Retires base u1 [plain base 49 4] u2 := retire_plain (m1 ▸ loaded) live1 16 p1 rfl e2
  let u3 := step instructions[17]! u2
  have e3 := width_shift u2 live2
  have p3 : u3.rip = base + 57 := by rw [show u3.rip = _ from e3.ipEq, p2]; exact add_offset base 53 4
  have shift : BitVec.ofNat 64 (blen + 7) >>> 3 = BitVec.ofNat 64 bytes := by
    apply BitVec.eq_of_toNat_eq
    have bound : blen ≤ 64 := Discv5.LogDistance.bitLength_bound _ 64
    have octets : bytes ≤ 8 := (Discv5.RLPHeader.lengthBytes_bound (s.regs.rdx))
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show blen + 7 < 2^64 by omega), Nat.mod_eq_of_lt (show bytes < 2^64 by omega),
      Nat.shiftRight_eq_div_pow]
    rfl
  have g3 : u3.regs = {s.regs with rcx := BitVec.ofNat 64 (blen - 1), r8 := BitVec.ofNat 64 bytes} := by
    simpa [g2, shift] using e3.regsEq
  have live3 := e3.live live2
  have m3 : u3.mem = s.mem := e3.memory.trans m2
  have r3 : Retires base u2 [plain base 53 4] u3 := retire_plain (m2 ▸ loaded) live2 17 p2 rfl e3
  let t := step instructions[18]! u3
  have e4 := long_tag u3 live3
  have gt : t.regs = {s.regs with rcx := BitVec.ofNat 64 (blen - 1), r8 := BitVec.ofNat 64 bytes, rax := (BitVec.ofNat 64 bytes + 183#64) &&& 4294967295#64} := by simpa [g3] using e4.regsEq
  have r4 : Retires base u3 [plain base 57 7] t := retire_plain (m3 ▸ loaded) live3 18 p3 rfl e4
  refine ⟨t, r1.trans (r2.trans (r3.trans r4)), ?_, e4.memory.trans m3, e4.live live3,
    ?_, ?_, ?_, ?_, congrArg Regs.r8 gt, ?_⟩
  · rw [e4.ipEq, p3]; exact add_offset base 57 7
  · rw [gt]
  · rw [gt]
  · rw [gt]
  · rw [gt]
  · rw [gt]
    have mask (v : BitVec 64) : (v &&& 4294967295#64).setWidth 8 = v.setWidth 8 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
      change (v.toNat &&& (2^32-1)) % 2^8 = v.toNat % 2^8
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (show 2^8 ∣ 2^32 by decide)]
    change ((BitVec.ofNat 64 bytes + 183#64) &&& 4294967295#64).setWidth 8 = Discv5.RLPHeader.prefixByte s.regs.rdx 0x80#64
    rw [mask, show Discv5.RLPHeader.prefixByte s.regs.rdx 0x80#64 = BitVec.ofNat 8 (183 + bytes) from if_neg large]
    change (BitVec.ofNat 64 bytes + BitVec.ofNat 64 183).setWidth 8 = _
    rw [← BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le (by decide), Nat.add_comm]

private theorem trace_loop {base : Address} {s : Cpu} {n : Nat} (bound : n ≤ 8)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = (if n = 0 then base + 97#64 else base + 77#64))
    (count : s.regs.rcx = bitCount n) (back : canonical (base + 77#64) = true)
    (room : Separation base s.regs.rsp (dst s) n) :
    ∃ t, Retires base s (loopTrace base (length s) n (dst s)) t ∧
      t.rip = base + 97#64 ∧ dst t = dst s + BitVec.ofNat 64 n ∧
      length t = length s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.r9 = s.regs.r9 ∧
      ImageLoaded base t.mem := by
  induction n generalizing s with
  | zero => exact ⟨s, .done _, pc, (BitVec.add_zero _).symm, rfl, rfl, rfl, loaded⟩
  | succ n ih =>
    have atPC : s.rip = base + 77#64 := by simpa using pc
    have codeApart : ∀ j < 109, base + BitVec.ofNat 64 j ≠ dst s := by
      intro j hj
      simpa using room.code 0 (by omega) j hj
    obtain ⟨v, scanned, ptr, sp, val, keepSrc, rcx, mem, vip⟩ :=
      round (by omega : n < 8) loaded live atPC count back codeApart
    have stillLoaded : ImageLoaded base v.mem := by rw [mem]; exact stable_code loaded codeApart _
    have running : v.ms = none := (congrArg Cpu.ms scanned.frame).symm.trans live
    have next : Separation base v.regs.rsp (dst v) n := by
      change Separation base v.regs.rsp v.regs.rdi n
      rw [sp, ptr]
      exact room.tail
    obtain ⟨t, tail, ret, out, len, stack, source, loadedT⟩ :=
      ih (s := v) (by omega) stillLoaded running vip rcx next
    change Retires base v (loopTrace base v.regs.rdx n v.regs.rdi) t at tail
    rw [ptr, val] at tail
    refine ⟨t, scanned.trans tail, ret, ?_, len.trans val, stack.trans sp, source.trans keepSrc, loadedT⟩
    change dst t = v.regs.rdi + BitVec.ofNat 64 n at out
    rw [out, ptr, add_offset (dst s) 1 n, Nat.add_comm]

private theorem off_one {base p stack : Address} {n : Nat} (room : Separation base stack p (n+1)) :
    ∀ j < 109, base + BitVec.ofNat 64 j ≠ p := by
  intro j hj
  simpa using room.code 0 (by omega) j hj

private theorem mask_low (v : Address) : (v &&& 4294967295#64).setWidth 8 = v.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  change (v.toNat &&& (2^32-1)) % 2^8 = v.toNat % 2^8
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (show 2^8 ∣ 2^32 by decide)]

private theorem header_run {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = (if (length s).toNat ≤ 55 then base + 32#64 else base + 45#64))
    (join : canonical (base + 97#64) = true) (back : canonical (base + 77#64) = true)
    (room : Separation base s.regs.rsp (dst s) (header (length s)).length) :
    ∃ t, Retires base s (headerTrace base (dst s) (length s)) t ∧
      t.rip = base + 97#64 ∧ dst t = dst s + BitVec.ofNat 64 (header (length s)).length ∧
      length t = length s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.r9 = s.regs.r9 ∧
      ImageLoaded base t.mem := by
  let val := length s
  let p := dst s
  let mark := Discv5.RLPHeader.prefixByte val 0x80#64
  by_cases small : val.toNat ≤ 55
  · have atPC : s.rip = base + 32#64 := by simpa [val, small] using pc
    have size : (header val).length = 1 := by rw [header_length, if_pos small]
    have room' : Separation base s.regs.rsp p 1 := size ▸ room
    let u := step instructions[11]! s
    have e1 := short_tag s live
    have ip1 : u.rip = base + 38#64 := by rw [show u.rip = _ from e1.ipEq, atPC]; exact add_offset base 32 6
    have g1 : u.regs = {s.regs with rax := (val + 128#64) &&& 4294967295#64} := e1.regsEq
    have m1 : u.mem = s.mem := e1.memory
    have l1 := e1.live live
    have r1 := retire_plain loaded live 11 atPC rfl e1
    have byte : (u.regs.get .rax).setWidth 8 = mark := by
      change u.regs.rax.setWidth 8 = _
      rw [g1]
      change ((val + 128#64) &&& 4294967295#64).setWidth 8 = _
      rw [mask_low, show mark = BitVec.ofNat 8 (128 + val.toNat) from if_pos small,
        BitVec.setWidth_add _ _ (by decide), BitVec.ofNat_add, BitVec.add_comm]
      rfl
    have ptr1 : dst u = p := by change u.regs.rdi = _; rw [g1]
    let v := step instructions[12]! u
    have e2 := store u l1 .rax 2
    have ip2 : v.rip = base + 40#64 := by rw [show v.rip = _ from e2.ipEq, ip1]; exact add_offset base 38 2
    have r2 := retire_store (m1 ▸ loaded) l1 12 .rax 2 rfl ip1 p mark ptr1 byte
    have m2 : v.mem = s.mem.write p mark := by rw [show v.mem = _ from e2.memory, m1, byte]; exact congrArg (fun a => s.mem.write a mark) ptr1
    have loadV : ImageLoaded base v.mem := by rw [m2]; exact stable_code loaded (off_one room') _
    have l2 := e2.live l1
    let w := step instructions[13]! v
    have e3 := increment v l2
    have ip3 : w.rip = base + 43#64 := by rw [show w.rip = _ from e3.ipEq, ip2]; exact add_offset base 40 3
    have r3 := retire_plain loadV l2 13 ip2 rfl e3
    have can : canonical (w.rip + 54#64) = true := by rw [ip3, add_offset base 43 54]; exact join
    let t := step instructions[14]! w
    have e4 := copy_jump w (e3.live l2) can
    have r4 := retire_plain (e3.memory ▸ loadV) (e3.live l2) 14 ip3 rfl e4
    have gs : t.regs = w.regs := e4.regsEq
    rw [show w.regs = _ from e3.regsEq, show v.regs = u.regs from e2.regsEq, g1] at gs
    refine ⟨t, by simpa [headerTrace, val, small, p, mark] using r1.trans (r2.trans (r3.trans r4)), ?_, ?_, ?_, ?_, ?_,
      (e4.memory.trans e3.memory) ▸ loadV⟩
    · rw [e4.ipEq, ip3]; exact add_offset base 43 54
    · change t.regs.rdi = _
      rw [gs, size]
      rfl
    · change t.regs.rdx = _; rw [gs]
    · rw [gs]
    · rw [gs]
  · have atPC : s.rip = base + 45#64 := by simpa [val, small] using pc
    let n := lengthBytes val
    have size : (header val).length = n + 1 := by rw [header_length, if_neg small]
    have room' : Separation base s.regs.rsp p (n+1) := size ▸ room
    obtain ⟨u, init, ip, m, liveU, ptr, len, saved, sp, width, byte⟩ := long_setup loaded live atPC small
    have loadU : ImageLoaded base u.mem := m ▸ loaded
    let v := step instructions[19]! u
    have e1 := store u liveU .rax 2
    have r1 := retire_store loadU liveU 19 .rax 2 rfl ip p mark ptr byte
    have ip1 : v.rip = base + 66#64 := by rw [show v.rip = _ from e1.ipEq, ip]; exact add_offset base 64 2
    have m1 : v.mem = s.mem.write p mark := by
      rw [show v.mem = _ from e1.memory, m, show (u.regs.get .rax).setWidth 8 = mark from byte, ptr]
    have loadV : ImageLoaded base v.mem := by rw [m1]; exact stable_code loaded (off_one room') _
    let w := step instructions[20]! v
    have l1 := e1.live liveU
    have e2 := increment v l1
    have ip2 : w.rip = base + 69#64 := by rw [show w.rip = _ from e2.ipEq, ip1]; exact add_offset base 66 3
    have r2 := retire_plain loadV l1 20 ip1 rfl e2
    let x := step instructions[21]! w
    have l2 := e2.live l1
    have e3 := initial_count w l2
    have ip3 : x.rip = base + 77#64 := by rw [show x.rip = _ from e3.ipEq, ip2]; exact add_offset base 69 8
    have r3 := retire_plain (e2.memory ▸ loadV) l2 21 ip2 rfl e3
    have g2 : w.regs = {u.regs with rdi := p + 1#64} := by
      rw [show w.regs = _ from e2.regsEq, show v.regs = _ from e1.regsEq, ptr]
      rfl
    have g3 : x.regs = {u.regs with rdi := p + 1#64, rcx := bitCount n} := by
      have h : BitVec.ofNat 64 n * 8#64 = bitCount n := by
        change BitVec.ofNat 64 n * BitVec.ofNat 64 8 = BitVec.ofNat 64 (n*8)
        rw [← BitVec.ofNat_mul]
      simpa [g2, width, h, n, val] using e3.regsEq
    have newPtr : dst x = p + 1#64 := congrArg Regs.rdi g3
    have stack : x.regs.rsp = s.regs.rsp := (congrArg Regs.rsp g3).trans sp
    have source : x.regs.r9 = s.regs.r9 := (congrArg Regs.r9 g3).trans saved
    have count : length x = val := (congrArg Regs.rdx g3).trans len
    have next : Separation base x.regs.rsp (dst x) n := by rw [stack,newPtr]; exact room'.tail
    have nz : n ≠ 0 := by
      have positive : 0 < n := Discv5.RLPHeader.lengthBytes_positive val (by omega)
      omega
    obtain ⟨t, tail, ret, out, keepLen, keepStack, keepSource, loadT⟩ :=
      trace_loop (s := x) (show n ≤ 8 from Discv5.RLPHeader.lengthBytes_bound _)
        ((e3.memory.trans e2.memory) ▸ loadV) (e3.live l2)
        (by rw [if_neg nz]; exact ip3) (congrArg Regs.rcx g3) back next
    rw [count, newPtr] at tail
    refine ⟨t, ?_, ret, ?_, keepLen.trans count, keepStack.trans stack, keepSource.trans source, loadT⟩
    · simpa [headerTrace, val, small, p, mark, n, List.append_assoc] using
        init.trans (r1.trans (r2.trans (r3.trans tail)))
    · rw [out, newPtr, size, add_offset p 1 n, Nat.add_comm]

private theorem read_bytes_length (m : Mem) (p : Address) (n : Nat) : (readBytes m p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [Discv5.Copy.X86_64.readBytes, ih]

theorem data_length (s : Cpu) : (dataBytes s).length = (length s).toNat := read_bytes_length _ _ _

theorem data_one {s : Cpu} (one : length s = 1#64) :
    dataBytes s = [s.mem.read (src s)] := by unfold dataBytes; rw [one]; rfl

theorem literal_result {s : Cpu} (h : literal s) : result s = [s.mem.read (src s)] := by
  change length s = 1#64 ∧ (s.mem.read (src s)).toNat < 128 at h
  simp [result, data_one h.1, reference, h.2]

theorem general_result {s : Cpu} (h : ¬literal s) : result s = header (length s) ++ dataBytes s := by
  by_cases one : length s = 1#64
  · have n : ¬ (s.mem.read (src s)).toNat < 128 := fun lt => h ⟨one, lt⟩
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

private theorem source_stable (m : Mem) (p q : Address) (b : BitVec 8) (n : Nat)
    (apart : ∀ j < n, q + BitVec.ofNat 64 j ≠ p) :
    readBytes (m.write p b) q n = readBytes m q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have first : q ≠ p := by simpa using apart 0 (by omega)
    have rest : ∀ j < n, q + 1#64 + BitVec.ofNat 64 j ≠ p := by
      intro j hj
      rw [add_offset q 1 j]
      exact apart (1+j) (by omega)
    change (m.write p b).read q :: readBytes (m.write p b) (q + 1#64) n =
      m.read q :: readBytes m (q + 1#64) n
    rw [Mem.read_write_ne _ _ _ _ first, ih (q + 1#64) rest]

private theorem copy_repeat {base : Address} {s : Cpu} (n : Nat) (bound : n < 2^64)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (direction : s.flags.df = false)
    (pc : s.rip = base + 103#64) (count : s.regs.rcx = BitVec.ofNat 64 n)
    (room : Separation base s.regs.rsp (dst s) n)
    (apart : ∀ i < n, ∀ j < n, src s + BitVec.ofNat 64 i ≠ dst s + BitVec.ofNat 64 j)
    (target : canonical (continuation s) = true) :
    ∃ t, Retires base s (copyTrace base (dst s) (src s) s.regs.rsp (readBytes s.mem (src s) n)) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = dst s + BitVec.ofNat 64 n := by
  induction n generalizing s with
  | zero =>
    let u := step instructions[31]! s
    have e := repeat_exit s live count
    have ip : u.rip = base + 105#64 := by rw [show u.rip = _ from e.ipEq, pc]; exact add_offset base 103 2
    have gr : u.regs = s.regs := e.regsEq
    have mem : u.mem = s.mem := e.memory
    have eq : continuation u = continuation s := by simp [continuation, gr, mem]
    have first : Retires base s [plain base 103 2] u := by
      apply retire_plain loaded live 31 pc ?_ e
      change (if s.regs.rcx = 0#64 then _ else _) = _
      rw [if_pos count]
    obtain ⟨t, tail, ret, sp, p⟩ := pointer_return (mem ▸ loaded) (e.live live) ip (by rw [eq]; exact target)
    rw [gr] at tail sp p
    exact ⟨t, first.trans tail, ret.trans eq, sp, by simpa using p⟩
  | succ n ih =>
    have positive : s.regs.rcx ≠ 0#64 := by
      intro eq
      have nat := congrArg BitVec.toNat (count.symm.trans eq)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at nat
    let next := step instructions[31]! s
    let b := s.mem.read (src s)
    have effect := repeat_byte s live direction positive
    have first : Retires base s [⟨base + 103#64, 2, some (src s, 1), some (dst s,b)⟩] next := by
      refine retire loaded live 31 pc ?_ effect rfl
      change (if s.regs.rcx = 0#64 then _ else _) = _
      rw [if_neg positive, pc]
      rfl
    have m : next.mem = s.mem.write (dst s) b := effect.memory
    have g : next.regs = {s.regs with rcx := s.regs.rcx - 1, rdi := dst s + 1, rsi := src s + 1} := effect.regsEq
    have gSrc : src next = src s + 1#64 := congrArg Regs.rsi g
    have gDst : dst next = dst s + 1#64 := congrArg Regs.rdi g
    have sp : next.regs.rsp = s.regs.rsp := by rw [g]
    have cont : continuation next = continuation s := by
      rw [show continuation next = next.mem.readN next.regs.rsp 8 from rfl, m, sp]
      exact stable_read _ _ _ _ 8 (fun j hj => by simpa using room.stackSlot 0 (by omega) j hj)
    have nextCount : next.regs.rcx = BitVec.ofNat 64 n := by
      rw [g, count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have loadedNext : ImageLoaded base next.mem := by rw [m]; exact stable_code loaded (off_one room) b
    have directionNext : next.flags.df = false :=
      (congrArg (fun t : Cpu => t.flags.df) effect.frame).symm.trans direction
    have nextRoom : Separation base next.regs.rsp (dst next) n := by rw [sp, gDst]; exact room.tail
    have nextApart (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
        src next + BitVec.ofNat 64 i ≠ dst next + BitVec.ofNat 64 j := by
      rw [gSrc, gDst, add_offset (src s) 1 i, add_offset (dst s) 1 j]
      exact apart (1+i) (by omega) (1+j) (by omega)
    obtain ⟨t, tail, ret, stack, value⟩ :=
      ih (s := next) (by omega) loadedNext (effect.live live) directionNext
        (effect.ipEq.trans pc) nextCount nextRoom nextApart (by rw [cont]; exact target)
    rw [gDst, gSrc, sp, m, source_stable _ _ _ _ _ (fun j hj => by
      rw [add_offset (src s) 1 j]
      simpa using apart (1+j) (by omega) 0 (by omega))] at tail
    exact ⟨t, first.trans tail, ret.trans cont, by rw [stack, sp],
      by rw [value, gDst, add_offset (dst s) 1 n, Nat.add_comm]⟩

theorem loop_writes (m : Mem) (base p : Address) (v : BitVec 64) (n : Nat) :
    (loopTrace base v n p).foldl applyWrite m = writeBytes m p (Discv5.StoreBE.encode v n) := by
  induction n generalizing m p with
  | zero => rfl
  | succ n ih =>
    simp only [loopTrace, List.foldl_append, List.foldl_cons, List.foldl_nil, plain, written,
      applyWrite, writeBytes, Discv5.StoreBE.encode]
    exact ih _ _

theorem header_writes (m : Mem) (base p : Address) (v : BitVec 64) :
    (headerTrace base p v).foldl applyWrite m = writeBytes m p (header v) := by
  by_cases short : v.toNat ≤ 55 <;>
    simp [headerTrace, short, header, Discv5.RLPHeader.reference, Discv5.RLPHeader.payload,
      plain, written, applyWrite, writeBytes, Discv5.StoreBE.X86_64.writeBytes, loop_writes]

theorem copy_writes (m : Mem) (base p q sp : Address) (bytes : List (BitVec 8)) :
    (copyTrace base p q sp bytes).foldl applyWrite m = writeBytes m p bytes := by
  induction bytes generalizing m p q with
  | nil => rfl
  | cons b rest ih => exact ih _ _ _

private theorem entry_branch {s : Cpu} (loaded : ImageLoaded s.rip s.mem)
    (live : s.ms = none) (target : canonical (s.rip + 23#64) = true) :
    ∃ t, Retires s.rip s [plain s.rip 0 4, plain s.rip 4 2] t ∧
      t.rip = (if length s = 1#64 then s.rip + 6#64 else s.rip + 23#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem := by
  obtain ⟨e, flag⟩ := compare_one s live
  let u := step instructions[0]! s
  have pc : u.rip = s.rip + 4#64 := e.ipEq
  have mu : u.mem = s.mem := e.memory
  have r1 : Retires s.rip s [plain s.rip 0 4] u := retire_plain loaded live 0 (BitVec.add_zero _).symm rfl e
  have dst : canonical (u.rip + 19#64) = true := by rw [pc, add_offset s.rip 4 19]; exact target
  let t := step instructions[1]! u
  have next := branch_one u (e.live live) dst
  have r2 : Retires s.rip u [plain s.rip 4 2] t := retire_plain (mu ▸ loaded) (e.live live) 1 pc rfl next
  refine ⟨t, r1.trans r2, ?_, next.regsEq.trans e.regsEq, next.memory.trans mu⟩
  change u.flags.zf = _ at flag
  rw [next.ipEq, flag, pc]
  by_cases one : length s = 1#64 <;> simp [one, BitVec.add_assoc]

private theorem literal_branch_run {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 6#64) (target : canonical (base + 23#64) = true) :
    ∃ t, Retires base s [readLiteral base (src s), plain base 9 5, plain base 14 2] t ∧
      t.rip = (if (s.mem.read (src s)).toNat < 128 then base + 16#64 else base + 23#64) ∧
      t.regs = {s.regs with rax := (s.mem.read (src s)).zeroExtend 64} ∧ t.mem = s.mem := by
  let byte := s.mem.read (src s)
  let u := step instructions[2]! s
  have e1 := load_literal s live
  have r1 : Retires base s [readLiteral base (src s)] u := by
    refine retire loaded live 2 pc ?_ e1 rfl
    change Access.mk s.rip 3 (some (({base := some .rsi} : Ea).addr s (s.rip + 3), 1)) none = _
    simp [Ea.addr, Ea.offset, Regs.get, pc, readLiteral, src]
  have p1 : u.rip = base + 9#64 := by rw [show u.rip = _ from e1.ipEq, pc]; exact add_offset base 6 3
  have m1 : u.mem = s.mem := e1.memory
  have l1 := e1.live live
  let v := step instructions[3]! u
  obtain ⟨e2, cf⟩ := literal_compare u l1
  have r2 := retire_plain (m1 ▸ loaded) l1 3 p1 rfl e2
  have p2 : v.rip = base + 14#64 := by rw [show v.rip = _ from e2.ipEq, p1]; exact add_offset base 9 5
  have m2 : v.mem = s.mem := e2.memory.trans m1
  have l2 := e2.live l1
  have can : canonical (v.rip + 9#64) = true := by rw [p2, add_offset base 14 9]; exact target
  let t := step instructions[4]! v
  have e3 := literal_branch v l2 can
  have r3 := retire_plain (m2 ▸ loaded) l2 4 p2 rfl e3
  refine ⟨t, r1.trans (r2.trans r3), ?_, e3.regsEq.trans (e2.regsEq.trans e1.regsEq), e3.memory.trans m2⟩
  change v.flags.cf = decide (u.regs.rax.toNat % 2^32 < 128) at cf
  rw [e3.ipEq, cf, e1.regsEq, p2]
  have h : (byte.zeroExtend 64).toNat % 2^32 = byte.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [ Nat.mod_eq_of_lt (show byte.toNat < 2^64 by have := byte.isLt; omega),
      Nat.mod_eq_of_lt (show byte.toNat < 2^32 by have := byte.isLt; omega)]
  change (if decide ((byte.zeroExtend 64).toNat % 2^32 < 128) then _ else _) = _
  rw [h]
  by_cases small : byte.toNat < 128 <;> simp [byte, small, BitVec.add_assoc]

private theorem compare_for_header {base : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 23#64)
    (target : canonical (base + 45#64) = true) :
    ∃ t, Retires base s [plain base 23 3, plain base 26 4, plain base 30 2] t ∧
      t.rip = (if (length s).toNat ≤ 55 then base + 32#64 else base + 45#64) ∧
      t.regs = {s.regs with r9 := src s} ∧ t.mem = s.mem := by
  let u := step instructions[8]! s
  have e1 := save_source s live
  have p1 : u.rip = base + 26#64 := by rw [show u.rip = _ from e1.ipEq, pc]; exact add_offset base 23 3
  have r1 := retire_plain loaded live 8 pc rfl e1
  have m1 : u.mem = s.mem := e1.memory
  have live1 := e1.live live
  let v := step instructions[9]! u
  obtain ⟨e2, flags⟩ := compare_short u live1
  have p2 : v.rip = base + 30#64 := by rw [show v.rip = _ from e2.ipEq, p1]; exact add_offset base 26 4
  have r2 := retire_plain (m1 ▸ loaded) live1 9 p1 rfl e2
  have m2 : v.mem = s.mem := e2.memory.trans m1
  have live2 := e2.live live1
  have can : canonical (v.rip + 15#64) = true := by rw [p2, add_offset base 30 15]; exact target
  let t := step instructions[10]! v
  have e3 := branch_short v live2 can
  have r3 := retire_plain (m2 ▸ loaded) live2 10 p2 rfl e3
  refine ⟨t, r1.trans (r2.trans r3), ?_, e3.regsEq.trans (e2.regsEq.trans e1.regsEq), e3.memory.trans m2⟩
  change (v.flags.cf || v.flags.zf) = _ at flags
  rw [e3.ipEq, flags, p2]
  have len : (length u).toNat = (length s).toNat := by
    change u.regs.rdx.toNat = _
    rw [show u.regs = _ from e1.regsEq]
  rw [len]
  by_cases h : (length s).toNat ≤ 55 <;> simp [h, BitVec.add_assoc]

private theorem literal_tail {s u : Cpu} (loaded : ImageLoaded s.rip u.mem) (live : u.ms = none)
    (pc : u.rip = s.rip + 16#64) (mem : u.mem = s.mem) (ptr : dst u = dst s)
    (stack : u.regs.rsp = s.regs.rsp) (value : u.regs.rax = (s.mem.read (src s)).zeroExtend 64)
    (target : canonical (continuation s) = true) (room : Separation s.rip s.regs.rsp (dst s) 1) :
    ∃ t, Retires s.rip u
      [written s.rip 16 2 (dst s) (s.mem.read (src s)), plain s.rip 18 4, returned s.rip 22 s.regs.rsp] t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = dst s + 1#64 := by
  let b := s.rip
  let byte := s.mem.read (src s)
  have data : (u.regs.get .rax).setWidth 8 = byte := by
    change u.regs.rax.setWidth 8 = _
    rw [value]
    simp [byte, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  let v := step instructions[5]! u
  have e1 := store u live .rax 2
  have r1 := retire_store loaded live 5 .rax 2 rfl pc _ byte ptr data
  have p1 : v.rip = b + 18#64 := by rw [show v.rip = _ from e1.ipEq, pc]; exact add_offset b 16 2
  have m1 : v.mem = s.mem.write (dst s) byte := by
    rw [show v.mem = _ from e1.memory, mem, data]
    exact congrArg (fun a => s.mem.write a byte) ptr
  have imageV : ImageLoaded b v.mem := by rw [m1]; exact stable_code (mem ▸ loaded) (off_one room) byte
  have l1 := e1.live live
  let w := step instructions[6]! v
  have e2 := short_pointer v l1
  have p2 : w.rip = b + 22#64 := by rw [show w.rip = _ from e2.ipEq, p1]; exact add_offset b 18 4
  have r2 := retire_plain imageV l1 6 p1 rfl e2
  have m2 : w.mem = v.mem := e2.memory
  have g2 : w.regs = {u.regs with rax := dst s + 1#64} := by
    have g : w.regs = {v.regs with rax := v.regs.rdi + 1} := e2.regsEq
    rw [show v.regs = u.regs from e1.regsEq] at g
    change u.regs.rdi = dst s at ptr
    rw [ptr] at g
    exact g
  have eq : continuation w = continuation s := by
    rw [show continuation w = w.mem.readN w.regs.rsp 8 from rfl, g2, stack, m2, m1]
    exact stable_read _ _ _ _ 8 (fun j hj => by simpa using room.stackSlot 0 (by decide) j hj)
  let t := step instructions[7]! w
  have l2 := e2.live l1
  have e3 := return_step w l2 (by rw [eq]; exact target)
  have wStack : w.regs.rsp = s.regs.rsp := by rw [g2]; exact stack
  have good : canonical (continuation w) = true := by rw [eq]; exact target
  have r3 : Retires b w [returned b 22 s.regs.rsp] t := retire_return (m2 ▸ imageV) l2 7 rfl p2 _ wStack good
  have tRegs : t.regs = {w.regs with rsp := w.regs.rsp + 8} := e3.regsEq
  exact ⟨t, r1.trans (r2.trans r3), e3.ipEq.trans eq,
    by simpa only [tRegs] using congrArg (· + 8#64) wStack, by rw [tRegs, g2]⟩

theorem write_append (m : Mem) (p : Address) (front tail : List (BitVec 8)) :
    writeBytes m p (front ++ tail) =
      writeBytes (writeBytes m p front) (p + BitVec.ofNat 64 front.length) tail := by
  induction front generalizing m p with
  | nil => simp [writeBytes, Discv5.StoreBE.X86_64.writeBytes]
  | cons b front ih =>
    simp only [List.cons_append, List.length_cons, writeBytes, Discv5.StoreBE.X86_64.writeBytes]
    change writeBytes (m.write p b) (p + 1#64) (front ++ tail) =
      writeBytes (writeBytes (m.write p b) (p + 1#64) front)
        (p + BitVec.ofNat 64 (front.length + 1)) tail
    rw [ih, add_offset p 1 front.length, Nat.add_comm]

private theorem patch_keeps_read {α : Type} (readOut : Mem → Address → Nat → α)
    (one : ∀ m p a b n, (∀ i < n, a + BitVec.ofNat 64 i ≠ p) → readOut (m.write p b) a n = readOut m a n)
    (m : Mem) (p a : Address) (bytes : List (BitVec 8)) (n : Nat)
    (apart : ∀ i < n, ∀ j < bytes.length, a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    readOut (writeBytes m p bytes) a n = readOut m a n := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b bs ih =>
    change readOut (writeBytes (m.write p b) (p + 1#64) bs) a n = _
    rw [ih, one]
    · intro i hi
      simpa using apart i hi 0 (by simp)
    · intro i hi j hj
      rw [add_offset p 1 j]
      exact apart i hi (1+j) (by simp; omega)

private theorem copy_start {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 97#64) :
    ∃ t, Retires base s [plain base 97 3, plain base 100 3] t ∧
      t.rip = base + 103#64 ∧ t.regs = {s.regs with rsi := s.regs.r9, rcx := length s} ∧ t.mem = s.mem := by
  let u := step instructions[29]! s
  have e1 := restore_source s live
  have p1 : u.rip = base + 100#64 := by rw [show u.rip = _ from e1.ipEq, pc]; exact add_offset base 97 3
  have m1 : u.mem = s.mem := e1.memory
  have r1 := retire_plain loaded live 29 pc rfl e1
  let t := step instructions[30]! u
  have e2 := set_counter u (e1.live live)
  have r2 := retire_plain (m1 ▸ loaded) (e1.live live) 30 p1 rfl e2
  have g1 : u.regs = {s.regs with rsi := s.regs.r9} := e1.regsEq
  refine ⟨t, r1.trans r2, ?_, ?_, e2.memory.trans m1⟩
  · rw [show t.rip = _ from e2.ipEq, p1]; exact add_offset base 100 3

  · have len : length u = length s := by change u.regs.rdx = _; rw [g1]
    rw [show t.regs = _ from e2.regsEq, len, g1]

private theorem general_path {s u : Cpu} (loaded : ImageLoaded s.rip u.mem)
    (live : u.ms = none) (direction : u.flags.df = false) (pc : u.rip = s.rip + 23#64)
    (mem : u.mem = s.mem) (p : dst u = dst s) (source : src u = src s) (size : length u = length s)
    (stack : u.regs.rsp = s.regs.rsp) (h : ¬literal s)
    (room : Separation s.rip s.regs.rsp (dst s) (output s).size)
    (apart : ∀ i < (input s).size, ∀ j < (output s).size, src s + BitVec.ofNat 64 i ≠ dst s + BitVec.ofNat 64 j)
    (canonicalCode : ∀ off < 109, canonical (s.rip + BitVec.ofNat 64 off) = true)
    (target : canonical (continuation s) = true) :
    ∃ t, Retires s.rip u
      ([plain s.rip 23 3, plain s.rip 26 4, plain s.rip 30 2] ++ headerTrace s.rip (dst s) (length s) ++
        [plain s.rip 97 3, plain s.rip 100 3] ++
        copyTrace s.rip (dst s + BitVec.ofNat 64 (header (length s)).length) (src s) s.regs.rsp (dataBytes s)) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = dst s + BitVec.ofNat 64 (output s).size := by
  let base := s.rip
  let n := (length s).toNat
  let heading := header (length s)
  let written := heading.length
  have total : (output s).size = written+n := by
    change (result s).length = _
    rw [general_result h, List.length_append, data_length]
  obtain ⟨v, checks, whereV, regsV, memV⟩ := compare_for_header loaded live pc (canonicalCode 45 (by decide))
  have mV := memV.trans mem
  have ptrV : dst v = dst s := (show dst v = dst u by change v.regs.rdi = _; rw [regsV]).trans p
  have lenV : length v = length s := (show length v = length u by change v.regs.rdx = _; rw [regsV]).trans size
  have spV : v.regs.rsp = s.regs.rsp := (show v.regs.rsp = u.regs.rsp by rw [regsV]).trans stack
  have srcV : v.regs.r9 = src s := (congrArg Regs.r9 regsV).trans source
  have canV : v.rip = (if (length v).toNat ≤ 55 then base + 32#64 else base + 45#64) := by
    rw [lenV, ← size]
    exact whereV
  have liveV : v.ms = none := (congrArg Cpu.ms checks.frame).symm.trans live
  have sub : Separation base v.regs.rsp (dst v) (header (length v)).length := by
    rw [spV, ptrV, lenV]
    constructor
    · intro i hi j hj
      exact room.code i (by change i < written at hi; rw [total]; omega) j hj
    · intro i hi j hj
      exact room.stackSlot i (by change i < written at hi; rw [total]; omega) j hj
  obtain ⟨w, head, whereW, ptrW, lenW, spW, srcW, loadW⟩ := header_run (memV ▸ loaded) liveV
    canV (canonicalCode 97 (by decide)) (canonicalCode 77 (by decide)) sub
  obtain ⟨x, start, whereX, regsX, memX⟩ :=
    copy_start loadW ((congrArg Cpu.ms head.frame).symm.trans liveV) whereW
  have newPtr : dst x = dst s + BitVec.ofNat 64 written := by
    change x.regs.rdi = _
    rw [regsX]
    exact ptrW.trans (by rw [ptrV, lenV])
  have newSrc : src x = src s := (congrArg Regs.rsi regsX).trans (srcW.trans srcV)
  have newStack : x.regs.rsp = s.regs.rsp := by rw [regsX]; exact spW.trans spV
  have newCount : x.regs.rcx = BitVec.ofNat 64 n :=
    (congrArg Regs.rcx regsX).trans (lenW.trans (lenV.trans (by simp [n, BitVec.ofNat_toNat])))
  have head' := head
  rw [ptrV, lenV] at head'
  have imageX : ImageLoaded base x.mem := memX ▸ loadW
  have mX : x.mem = writeBytes s.mem (dst s) heading := by rw [memX, head'.memory, header_writes, mV]
  have next : Separation base x.regs.rsp (dst x) n := by
    rw [newStack,newPtr]
    constructor
    · intro i hi j hj
      rw [add_offset (dst s) written i]
      exact room.code (written+i) (by rw [total]; omega) j hj
    · intro i hi j hj
      rw [add_offset (dst s) written i]
      exact room.stackSlot (written+i) (by rw [total]; omega) j hj
  have nonAlias (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
      src x + BitVec.ofNat 64 i ≠ dst x + BitVec.ofNat 64 j := by
    rw [newSrc, newPtr, add_offset (dst s) written j]
    exact apart i hi (written+j) (by rw [total]; omega)
  have continued : continuation x = continuation s := by
    rw [show continuation x = x.mem.readN x.regs.rsp 8 from rfl, newStack,mX]
    apply patch_keeps_read Mem.readN stable_read
    intro i hi j hj
    exact room.stackSlot j (by change j < written at hj; rw [total]; omega) i hi
  have dataX : readBytes x.mem (src s) n = dataBytes s := by
    rw [mX]
    apply patch_keeps_read readBytes source_stable
    intro i hi j hj
    exact apart i hi j (by change j < written at hj; rw [total]; omega)
  have prefixRun := checks.trans (head'.trans start)
  have liveX : x.ms = none := (congrArg Cpu.ms prefixRun.frame).symm.trans live
  have directionX : x.flags.df = false := (congrArg (fun t : Cpu => t.flags.df) prefixRun.frame).symm.trans direction
  obtain ⟨t, rest, atReturn, retStack, retPtr⟩ :=
    copy_repeat n (length s).isLt imageX liveX directionX whereX newCount next nonAlias
      (by rw [continued]; exact target)
  rw [newSrc, newStack, newPtr, dataX] at rest
  refine ⟨t, by simpa only [List.append_assoc] using prefixRun.trans rest, atReturn.trans continued,
    by rw [retStack, newStack], by rw [retPtr, newPtr, total, add_offset]⟩

theorem replay {s : Cpu} (loaded : ImageLoaded s.rip s.mem) (live : s.ms = none)
    (direction : s.flags.df = false)
    (canonicalCode : ∀ off < 109, canonical (s.rip + BitVec.ofNat 64 off) = true)
    (target : canonical (continuation s) = true)
    (room : Separation s.rip s.regs.rsp (dst s) (output s).size)
    (apart : ∀ i < (input s).size, ∀ j < (output s).size, src s + BitVec.ofNat 64 i ≠ dst s + BitVec.ofNat 64 j) :
    ∃ t, Retires s.rip s (callTrace s) t ∧ t.rip = continuation s ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = dst s + BitVec.ofNat 64 (output s).size := by
  obtain ⟨u, first, pc, regs, mem⟩ := entry_branch loaded live (canonicalCode 23 (by decide))
  have liveU : u.ms = none := (congrArg Cpu.ms first.frame).symm.trans live
  have directionU : u.flags.df = false := (congrArg (fun t : Cpu => t.flags.df) first.frame).symm.trans direction
  have imageU : ImageLoaded s.rip u.mem := mem ▸ loaded
  by_cases one : length s = 1#64
  · obtain ⟨v, test, pcV, rs, m⟩ := literal_branch_run imageU liveU (by simpa [one] using pc)
      (canonicalCode 23 (by decide))
    have source : src u = src s := congrArg Regs.rsi regs
    rw [source] at test
    rw [mem, source] at pcV rs
    have mV := m.trans mem
    have pV : dst v = dst s := by change v.regs.rdi = _; rw [rs, regs]
    have lV : length v = length s := by change v.regs.rdx = _; rw [rs, regs]
    have sV : src v = src s := by change v.regs.rsi = _; rw [rs, regs]
    have spV : v.regs.rsp = s.regs.rsp := by rw [rs, regs]
    have head := first.trans test
    have liveV : v.ms = none := (congrArg Cpu.ms head.frame).symm.trans live
    have dfV : v.flags.df = false := (congrArg (fun t : Cpu => t.flags.df) head.frame).symm.trans direction
    by_cases small : (s.mem.read (src s)).toNat < 128
    · have size : (output s).size = 1 := congrArg List.length (literal_result ⟨one, small⟩)
      obtain ⟨t, tail, ret, rsp, out⟩ := literal_tail (mV ▸ loaded) liveV (by simpa [small] using pcV)
        mV pV spV (congrArg Regs.rax rs) target (size ▸ room)
      exact ⟨t, by simpa [callTrace, one, small, List.append_assoc] using head.trans tail, ret, rsp,
        by simpa [size] using out⟩
    · have h : ¬literal s := fun pair => small pair.2
      obtain ⟨t, tail, ret, rsp, out⟩ := general_path (mV ▸ loaded) liveV dfV (by simpa [small] using pcV)
        mV pV sV lV spV h room apart canonicalCode target
      exact ⟨t, by simpa [callTrace, one, small, List.append_assoc] using head.trans tail, ret, rsp, out⟩
  · have h : ¬literal s := fun pair => one pair.1
    obtain ⟨t, tail, ret, rsp, out⟩ := general_path imageU liveU directionU (by simpa [one] using pc)
      mem (congrArg Regs.rdi regs) (congrArg Regs.rsi regs) (congrArg Regs.rdx regs) (congrArg Regs.rsp regs)
      h room apart canonicalCode target
    exact ⟨t, by simpa [callTrace, one, List.append_assoc] using first.trans tail, ret, rsp, out⟩

end Discv5.RLPBytes.X86_64
