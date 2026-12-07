import Proofs.Discv5RLPUIntX86_64

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

namespace Discv5.RLPUInt.X86_64

open X86 Discv5.Baseline
open Discv5.StoreBE (bitCount)
open Discv5.LogDistance (bitLength)

private theorem fetch_at {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (i : Fin 26) (ip : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    fetch base s = some instructions[i.val]! := by
  have within : offsets[i.val]! < 2^64 :=
    (show ∀ j : Fin 26, offsets[j.val]! < 2^64 from by decide +kernel) i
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
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 26)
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
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 26)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (plainInsn : observe instructions[i.val]! s = ⟨s.rip, instructions[i.val]!.len, none, none⟩)
    (effect : Effect s (step instructions[i.val]! s) regs ip s.mem) :
    Retires base s [plain base offsets[i.val]! instructions[i.val]!.len] (step instructions[i.val]! s) :=
  retire loaded live i pc (plainInsn.trans (by rw [pc]; rfl)) effect rfl

private theorem retire_store {base : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 26) (r : GPR) (width : Nat)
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
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 26)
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
  code : ∀ i < n, ∀ j < 86, base + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 i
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
    (apart : ∀ j < 86, base + BitVec.ofNat 64 j ≠ ptr) (byte : BitVec 8) :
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
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (atPC : s.rip = base + 62#64)
    (count : s.regs.rcx = bitCount (n + 1)) (back : canonical (base + 62#64) = true)
    (apart : ∀ j < 86, base + BitVec.ofNat 64 j ≠ s.regs.rdi) :
    ∃ t, Retires base s
      [plain base 62 4, plain base 66 3, plain base 69 3,
       written base 72 2 s.regs.rdi (Discv5.StoreBE.byteAt s.regs.rsi n), plain base 74 3,
       plain base 77 3, plain base 80 2] t ∧
      t.regs.rdi = s.regs.rdi + 1#64 ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
      t.regs.rcx = bitCount n ∧ t.mem = s.mem.write s.regs.rdi (Discv5.StoreBE.byteAt s.regs.rsi n) ∧
      t.rip = (if n = 0 then base + 82#64 else base + 62#64) := by
  let s1 := step instructions[17]! s
  have e1 := decrement s live
  have p1 : s1.rip = base + 66 := by rw [show s1.rip = _ from e1.ipEq, atPC]; exact add_offset base 62 4
  have g1 : s1.regs = {s.regs with rcx := bitCount n} := by
    have d : bitCount (n+1) - 8#64 = bitCount n := Discv5.StoreBE.decrement_count n
    simpa [count, d] using e1.regsEq
  have live1 := e1.live live
  have m1 : s1.mem = s.mem := e1.memory
  have r1 : Retires base s [plain base 62 4] s1 :=
    retire_plain loaded live 17 atPC rfl e1
  let s2 := step instructions[18]! s1
  have e2 := move_length s1 live1
  have p2 : s2.rip = base + 69 := by rw [show s2.rip = _ from e2.ipEq, p1]; exact add_offset base 66 3
  have g2 : s2.regs = {s.regs with rcx := bitCount n, rax := s.regs.rsi} := by simpa [g1] using e2.regsEq
  have live2 := e2.live live1
  have m2 : s2.mem = s.mem := e2.memory.trans m1
  have r2 : Retires base s1 [plain base 66 3] s2 :=
    retire_plain (m1 ▸ loaded) live1 18 p1 rfl e2
  let s3 := step instructions[19]! s2
  have e3 := shift_data s2 live2
  have p3 : s3.rip = base + 72 := by rw [show s3.rip = _ from e3.ipEq, p2]; exact add_offset base 69 3
  have g3 : s3.regs = {s.regs with rcx := bitCount n, rax := s.regs.rsi >>> ((bitCount n).toNat % 64)} := by simpa [g2] using e3.regsEq
  have live3 := e3.live live2
  have m3 : s3.mem = s.mem := e3.memory.trans m2
  have r3 : Retires base s2 [plain base 69 3] s3 :=
    retire_plain (m2 ▸ loaded) live2 19 p2 rfl e3
  let octet := Discv5.StoreBE.byteAt s.regs.rsi n
  have dest : s3.regs.rdi = s.regs.rdi := by rw [g3]
  have byte : (s3.regs.get .rax).setWidth 8 = octet := by
    rw [show s3.regs.get .rax = s3.regs.rax from rfl, g3]
    exact Discv5.StoreBE.shifted_byte _ _ bound
  let s4 := step instructions[20]! s3
  have e4 : Effect s3 s4 s3.regs (s3.rip + 2)
      (s3.mem.write s3.regs.rdi ((s3.regs.get .rax).setWidth 8)) := store s3 live3 .rax 2
  have p4 : s4.rip = base + 74 := by rw [e4.ipEq, p3]; exact add_offset base 72 2
  have live4 := e4.live live3
  have m4 : s4.mem = s.mem.write s.regs.rdi octet := by rw [e4.memory, dest, byte, m3]
  have r4 : Retires base s3 [written base 72 2 s.regs.rdi octet] s4 :=
    retire_store (m3 ▸ loaded) live3 20 .rax 2 rfl p3 s.regs.rdi octet dest byte
  have loaded4 : ImageLoaded base s4.mem := by rw [m4]; exact stable_code loaded apart octet
  let s5 := step instructions[21]! s4
  have e5 : Effect s4 s5 {s4.regs with rdi := s4.regs.rdi + 1} (s4.rip + 3) s4.mem := increment s4 live4
  have p5 : s5.rip = base + 77 := by rw [e5.ipEq, p4]; exact add_offset base 74 3
  have live5 := e5.live live4
  have r5 : Retires base s4 [plain base 74 3] s5 :=
    retire_plain loaded4 live4 21 p4 rfl e5
  have g5 : s5.regs = {s.regs with rcx := bitCount n, rdi := s.regs.rdi + 1, rax := s.regs.rsi >>> ((bitCount n).toNat % 64)} := by simpa [e4.regsEq, g3] using e5.regsEq
  let s6 := step instructions[22]! s5
  obtain ⟨e6, zf⟩ := test s5 live5
  have p6 : s6.rip = base + 80 := by rw [show s6.rip = _ from e6.ipEq, p5]; exact add_offset base 77 3
  have live6 := e6.live live5
  have m5 : s5.mem = s4.mem := e5.memory
  have m6 : s6.mem = s4.mem := e6.memory.trans m5
  have r6 : Retires base s5 [plain base 77 3] s6 :=
    retire_plain (m5 ▸ loaded4) live5 22 p5 rfl e6
  let t := step instructions[23]! s6
  have can : canonical (s6.rip + 18446744073709551598#64) = true := by
    rw [p6, BitVec.add_assoc]
    exact back
  have e7 := branch_back s6 live6 can
  have r7 : Retires base s6 [plain base 80 2] t :=
    retire_plain (m6 ▸ loaded4) live6 23 p6 rfl e7
  have gt := e7.regsEq.trans (e6.regsEq.trans g5)
  refine ⟨t, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7))))),
    congrArg Regs.rdi gt, ?_, ?_, congrArg Regs.rcx gt, e7.memory.trans (m6.trans m4), ?_⟩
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
    (live : s.ms = none) (pc : s.rip = base + 82#64) (target : canonical (continuation s) = true) :
    ∃ t, Retires base s [plain base 82 3, returned base 85 s.regs.rsp] t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = s.regs.rdi := by
  let s1 := step instructions[24]! s
  have e1 := final_pointer s live
  have p1 : s1.rip = base + 85 := by rw [show s1.rip = _ from e1.ipEq, pc]; exact add_offset base 82 3
  have g1 : s1.regs = {s.regs with rax := s.regs.rdi} := e1.regsEq
  have m1 : s1.mem = s.mem := e1.memory
  have r1 : Retires base s [plain base 82 3] s1 := retire_plain loaded live 24 pc rfl e1
  have same : continuation s1 = continuation s := by simp [continuation, m1, g1]
  let t := step instructions[25]! s1
  have e2 : Effect s1 t {s1.regs with rsp := s1.regs.rsp + 8} (continuation s1) s1.mem :=
    return_step _ (e1.live live) (by rw [same]; exact target)
  have stack : s1.regs.rsp = s.regs.rsp := by rw [g1]
  have r2 : Retires base s1 [returned base 85 s.regs.rsp] t :=
    retire_return (m1 ▸ loaded) (e1.live live) 25 rfl p1 s.regs.rsp stack (by rw [same]; exact target)
  exact ⟨t, r1.trans r2, e2.ipEq.trans same, by rw [e2.regsEq, g1] <;> rfl, by rw [e2.regsEq, g1] <;> rfl⟩

private theorem loop {base : Address} {s : Cpu} {n : Nat} (bound : n ≤ 8)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = (if n = 0 then base + 82#64 else base + 62#64))
    (count : s.regs.rcx = bitCount n) (back : canonical (base + 62#64) = true)
    (target : canonical (continuation s) = true) (room : Separation base s.regs.rsp s.regs.rdi n) :
    ∃ t, Retires base s (loopTrace base s.regs.rsp s.regs.rsi n s.regs.rdi) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = s.regs.rdi + BitVec.ofNat 64 n := by
  induction n generalizing s with
  | zero => simpa [loopTrace] using pointer_return loaded live pc target
  | succ n ih =>
    have atPC : s.rip = base + 62#64 := by simpa using pc
    have codeApart : ∀ j < 86, base + BitVec.ofNat 64 j ≠ s.regs.rdi := by
      intro j hj
      simpa using room.code 0 (by omega) j hj
    obtain ⟨v, scanned, ptr, sp, val, rcx, mem, vip⟩ :=
      round (by omega : n < 8) loaded live atPC count back codeApart
    have sameRet : continuation v = continuation s := by
      rw [show continuation v = v.mem.readN v.regs.rsp 8 from rfl, sp, mem]
      exact stable_read _ _ _ _ 8 (by intro j hj; simpa using room.stackSlot 0 (by omega) j hj)
    have stillLoaded : ImageLoaded base v.mem := by rw [mem]; exact stable_code loaded codeApart _
    have running : v.ms = none := (congrArg Cpu.ms scanned.frame).symm.trans live
    have next : Separation base v.regs.rsp v.regs.rdi n := by rw [sp, ptr]; exact room.tail
    obtain ⟨t, tail, ret, stack, value⟩ := ih (s := v) (by omega) stillLoaded running vip rcx
      (by rw [sameRet]; exact target) next
    rw [sp, ptr, val] at tail
    refine ⟨t, scanned.trans tail, ret.trans sameRet, ?_, ?_⟩
    · rw [stack, sp]
    · rw [value, ptr, add_offset s.regs.rdi 1 n, Nat.add_comm]




private theorem test_branch {s : Cpu} (loaded : ImageLoaded s.rip s.mem) (live : s.ms = none)
    (target : canonical (s.rip + 13#64) = true) :
    ∃ t, Retires s.rip s [plain s.rip 0 3, plain s.rip 3 2] t ∧
      t.rip = (if s.regs.rsi = 0#64 then s.rip + 5#64 else s.rip + 13#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem := by
  let u := step instructions[0]! s
  obtain ⟨e1, zf⟩ := test_zero s live
  have p1 : u.rip = s.rip + 3#64 := e1.ipEq
  have m1 : u.mem = s.mem := e1.memory
  have r1 : Retires s.rip s [plain s.rip 0 3] u :=
    retire_plain loaded live 0 (BitVec.add_zero _).symm rfl e1
  have can : canonical (u.rip + 10#64) = true := by rw [p1, add_offset s.rip 3 10]; exact target
  let t := step instructions[1]! u
  have e2 := nonzero_branch u (e1.live live) can
  have r2 : Retires s.rip u [plain s.rip 3 2] t :=
    retire_plain (m1 ▸ loaded) (e1.live live) 1 p1 rfl e2
  refine ⟨t, r1.trans r2, ?_, e2.regsEq.trans e1.regsEq, e2.memory.trans m1⟩
  change u.flags.zf = _ at zf
  rw [e2.ipEq, zf, p1]
  by_cases zero : s.regs.rsi = 0#64 <;> simp [zero, BitVec.add_assoc]

private theorem compare_branch {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 13#64) (target : canonical (base + 30#64) = true) :
    ∃ t, Retires base s [plain base 13 7, plain base 20 2] t ∧
      t.rip = (if s.regs.rsi.toNat < 128 then base + 22#64 else base + 30#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem := by
  let u := step instructions[5]! s
  obtain ⟨e1, cf⟩ := compare s live
  have p1 : u.rip = base + 20#64 := by rw [show u.rip = _ from e1.ipEq, pc]; exact add_offset base 13 7
  have m1 : u.mem = s.mem := e1.memory
  have r1 : Retires base s [plain base 13 7] u := retire_plain loaded live 5 pc rfl e1
  have can : canonical (u.rip + 10#64) = true := by rw [p1, add_offset base 20 10]; exact target
  let t := step instructions[6]! u
  have e2 := branch_long u (e1.live live) can
  have r2 : Retires base u [plain base 20 2] t :=
    retire_plain (m1 ▸ loaded) (e1.live live) 6 p1 rfl e2
  refine ⟨t, r1.trans r2, ?_, e2.regsEq.trans e1.regsEq, e2.memory.trans m1⟩
  change u.flags.cf = _ at cf
  rw [e2.ipEq, cf, p1]
  by_cases short : s.regs.rsi.toNat < 128 <;> simp [short, BitVec.add_assoc]

private theorem short_finish {s u : Cpu} (loaded : ImageLoaded s.rip u.mem) (live : u.ms = none)
    (reg : u.regs = s.regs) (m : u.mem = s.mem) (target : canonical (continuation s) = true)
    (apart : Separation s.rip s.regs.rsp s.regs.rdi 1)
    (storeSite leaSite retSite : Fin 26) (storeLen : Nat)
    (prefixStep : Effect u (step instructions[storeSite.val]! u) u.regs
      (s.rip + BitVec.ofNat 64 offsets[leaSite.val]!)
      (u.mem.write s.regs.rdi (prefixByte s.regs.rsi)))
    (storeRun : Retires s.rip u [written s.rip offsets[storeSite.val]! storeLen s.regs.rdi (prefixByte s.regs.rsi)]
      (step instructions[storeSite.val]! u))
    (incInstr : instructions[leaSite.val]! = ⟨.lea .q .rax {base := some .rdi, disp := 1}, 4⟩)
    (retInstr : instructions[retSite.val]! = ⟨.ret, 1⟩)
    (retNext : offsets[leaSite.val]! + 4 = offsets[retSite.val]!) :
    ∃ t, Retires s.rip u [written s.rip offsets[storeSite.val]! storeLen s.regs.rdi (prefixByte s.regs.rsi),
      plain s.rip offsets[leaSite.val]! 4, returned s.rip offsets[retSite.val]! s.regs.rsp] t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = s.regs.rdi + 1#64 := by
  let b := s.rip
  let byte := prefixByte s.regs.rsi
  let u1 := step instructions[storeSite.val]! u
  have m1 : u1.mem = s.mem.write s.regs.rdi byte := by rw [prefixStep.memory, m]
  have load1 : ImageLoaded b u1.mem := by
    rw [m1]
    exact stable_code (m ▸ loaded) (fun j hj => by simpa using apart.code 0 (by decide) j hj) byte
  let u2 := step instructions[leaSite.val]! u1
  have live1 := prefixStep.live live
  have e2 : Effect u1 u2 {u1.regs with rax := u1.regs.rdi + 1} (u1.rip + 4) u1.mem := by
    unfold u2
    rw [incInstr]
    exact short_pointer u1 live1
  have ip2 : u2.rip = b + BitVec.ofNat 64 offsets[retSite.val]! := by
    rw [e2.ipEq]
    change u1.rip + BitVec.ofNat 64 4 = _
    rw [show u1.rip = b + BitVec.ofNat 64 offsets[leaSite.val]! from prefixStep.ipEq, add_offset b _ 4, retNext]
  have g2 : u2.regs = {s.regs with rax := s.regs.rdi + 1#64} := by
    have g1 : u1.regs = s.regs := prefixStep.regsEq.trans reg
    rw [e2.regsEq, g1]
    rfl
  have m2 : u2.mem = s.mem.write s.regs.rdi byte := e2.memory.trans m1
  have r2 : Retires b u1 [plain b offsets[leaSite.val]! 4] u2 := by
    have h := retire_plain load1 live1 leaSite prefixStep.ipEq (by rw [incInstr]; rfl) e2
    simpa only [incInstr, u2] using h
  have beforeRet : continuation u2 = continuation s := by
    rw [show continuation u2 = u2.mem.readN u2.regs.rsp 8 from rfl, g2, m2]
    exact stable_read _ _ _ _ 8 (fun j hj => by simpa using apart.stackSlot 0 (by decide) j hj)
  let t := step instructions[retSite.val]! u2
  have live2 := e2.live live1
  have e3 : Effect u2 t {u2.regs with rsp := u2.regs.rsp + 8} (continuation u2) u2.mem := by
    unfold t
    rw [retInstr]
    exact return_step _ live2 (by rw [beforeRet]; exact target)
  have r3 : Retires b u2 [returned b offsets[retSite.val]! s.regs.rsp] t :=
    retire_return (e2.memory ▸ load1) live2 retSite retInstr ip2 _ (by rw [g2])
      (by rw [beforeRet]; exact target)
  exact ⟨t, storeRun.trans (r2.trans r3), e3.ipEq.trans beforeRet,
    by rw [e3.regsEq, g2] <;> rfl, by rw [e3.regsEq, g2] <;> rfl⟩

private theorem zero_path {s u : Cpu} (loaded : ImageLoaded s.rip u.mem) (live : u.ms = none)
    (reg : u.regs = s.regs) (m : u.mem = s.mem) (target : canonical (continuation s) = true)
    (apart : Separation s.rip s.regs.rsp s.regs.rdi 1) (pc : u.rip = s.rip + 5#64)
    (zero : s.regs.rsi = 0#64) :
    ∃ t, Retires s.rip u [written s.rip 5 3 s.regs.rdi (prefixByte s.regs.rsi),
      plain s.rip 8 4, returned s.rip 12 s.regs.rsp] t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = s.regs.rdi + 1#64 := by
  let b := s.rip
  let byte := prefixByte s.regs.rsi
  have mark : byte = 0x80#8 := if_pos zero
  have e := store_zero u live
  have ptr : u.regs.rdi = s.regs.rdi := by rw [reg]
  have ip : u.rip + 3 = b + 8 := by rw [pc]; exact add_offset b 5 3
  have e' : Effect u (step instructions[2]! u) u.regs (b + 8) (u.mem.write s.regs.rdi byte) := by
    rw [← ip, ← ptr, mark]
    exact e
  have run : Retires b u [written b 5 3 s.regs.rdi byte] (step instructions[2]! u) := by
    refine retire loaded live 2 pc ?_ e' rfl
    change Access.mk u.rip 3 none (some (({base := some .rdi} : Ea).addr u (u.rip + 3), 0x80#8)) = _
    simp [Ea.addr, Ea.offset, Regs.get, written, ptr, pc, mark, b]
  exact short_finish loaded live reg m target apart 2 3 4 3 e' run rfl rfl rfl

private theorem literal_path {s u : Cpu} (loaded : ImageLoaded s.rip u.mem) (live : u.ms = none)
    (reg : u.regs = s.regs) (m : u.mem = s.mem) (target : canonical (continuation s) = true)
    (apart : Separation s.rip s.regs.rsp s.regs.rdi 1) (pc : u.rip = s.rip + 22#64)
    (nonzero : s.regs.rsi ≠ 0#64) (small : s.regs.rsi.toNat < 128) :
    ∃ t, Retires s.rip u [written s.rip 22 3 s.regs.rdi (prefixByte s.regs.rsi),
      plain s.rip 25 4, returned s.rip 29 s.regs.rsp] t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = s.regs.rdi + 1#64 := by
  let b := s.rip
  let byte := prefixByte s.regs.rsi
  have mark : (u.regs.get .rsi).setWidth 8 = byte := by
    rw [show u.regs.get .rsi = u.regs.rsi from rfl, reg]
    simp [byte, prefixByte, nonzero, small, BitVec.truncate_eq_setWidth]
  have ptr : u.regs.rdi = s.regs.rdi := by rw [reg]
  have e : Effect u (step instructions[7]! u) u.regs (u.rip + 3)
      (u.mem.write u.regs.rdi ((u.regs.get .rsi).setWidth 8)) := store u live .rsi 3
  have ip : u.rip + 3 = b + 25 := by rw [pc]; exact add_offset b 22 3
  have e' : Effect u (step instructions[7]! u) u.regs (b + 25) (u.mem.write s.regs.rdi byte) := by
    rw [← ip, ← ptr, ← mark]
    exact e
  have run := retire_store loaded live 7 .rsi 3 rfl pc s.regs.rdi byte ptr mark
  exact short_finish loaded live reg m target apart 7 8 9 3 e' run rfl rfl rfl

private theorem long_setup {s : Cpu} {base : Address} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 30#64) (large : ¬s.regs.rsi.toNat < 128) :
    ∃ t, Retires base s [plain base 30 4, plain base 34 4, plain base 38 4, plain base 42 7] t ∧
      t.rip = base + 49#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r8 = BitVec.ofNat 64 (lengthBytes s.regs.rsi) ∧
      (t.regs.rax.setWidth 8) = prefixByte s.regs.rsi := by
  let blen := bitLength s.regs.rsi
  let bytes := lengthBytes s.regs.rsi
  let u1 := step instructions[10]! s
  have nz : s.regs.rsi ≠ 0#64 := fun h => by rw [h] at large; exact large (by decide)
  have e1 := bit_scan s live nz
  have g1 : u1.regs = {s.regs with rcx := BitVec.ofNat 64 (blen - 1)} := e1.regsEq
  have p1 : u1.rip = base + 34 := by rw [show u1.rip = _ from e1.ipEq, pc]; exact add_offset base 30 4
  have live1 := e1.live live
  have m1 : u1.mem = s.mem := e1.memory
  have r1 : Retires base s [plain base 30 4] u1 := retire_plain loaded live 10 pc rfl e1
  let u2 := step instructions[11]! u1
  have e2 := width_sum u1 live1
  have p2 : u2.rip = base + 38 := by rw [show u2.rip = _ from e2.ipEq, p1]; exact add_offset base 34 4
  have arithmetic : BitVec.ofNat 64 (blen - 1) + 8#64 = BitVec.ofNat 64 (blen + 7) := by
    change BitVec.ofNat 64 (blen - 1) + BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_add]
    have nonzero : blen ≠ 0 := fun h => nz ((Discv5.LogDistance.bitLength_zero_iff _).mp h)
    exact congrArg (BitVec.ofNat 64) (by omega)
  have g2 : u2.regs = {s.regs with rcx := BitVec.ofNat 64 (blen - 1), r8 := BitVec.ofNat 64 (blen + 7)} := by
    simpa [g1, arithmetic] using e2.regsEq
  have live2 := e2.live live1
  have m2 : u2.mem = s.mem := e2.memory.trans m1
  have r2 : Retires base u1 [plain base 34 4] u2 := retire_plain (m1 ▸ loaded) live1 11 p1 rfl e2
  let u3 := step instructions[12]! u2
  have e3 := width_shift u2 live2
  have p3 : u3.rip = base + 42 := by rw [show u3.rip = _ from e3.ipEq, p2]; exact add_offset base 38 4
  have shift : BitVec.ofNat 64 (blen + 7) >>> 3 = BitVec.ofNat 64 bytes := by
    apply BitVec.eq_of_toNat_eq
    have bound : blen ≤ 64 := Discv5.LogDistance.bitLength_bound _ 64
    have octets : bytes ≤ 8 := lengthBytes_bound _
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show blen + 7 < 2^64 by omega), Nat.mod_eq_of_lt (show bytes < 2^64 by omega),
      Nat.shiftRight_eq_div_pow]
    rfl
  have g3 : u3.regs = {s.regs with rcx := BitVec.ofNat 64 (blen - 1), r8 := BitVec.ofNat 64 bytes} := by
    simpa [g2, shift] using e3.regsEq
  have live3 := e3.live live2
  have m3 : u3.mem = s.mem := e3.memory.trans m2
  have r3 : Retires base u2 [plain base 38 4] u3 := retire_plain (m2 ▸ loaded) live2 12 p2 rfl e3
  let t := step instructions[13]! u3
  have e4 := long_tag u3 live3
  have gt : t.regs = {s.regs with rcx := BitVec.ofNat 64 (blen - 1), r8 := BitVec.ofNat 64 bytes, rax := (BitVec.ofNat 64 bytes + 128#64) &&& 4294967295#64} := by simpa [g3] using e4.regsEq
  have r4 : Retires base u3 [plain base 42 7] t := retire_plain (m3 ▸ loaded) live3 13 p3 rfl e4
  refine ⟨t, r1.trans (r2.trans (r3.trans r4)), ?_, e4.memory.trans m3, e4.live live3,
    ?_, ?_, ?_, congrArg Regs.r8 gt, ?_⟩
  · rw [e4.ipEq, p3]; exact add_offset base 42 7
  · rw [gt]
  · rw [gt]
  · rw [gt]
  · rw [gt]
    have mask (v : BitVec 64) : (v &&& 4294967295#64).setWidth 8 = v.setWidth 8 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
      change (v.toNat &&& (2^32-1)) % 2^8 = v.toNat % 2^8
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (show 2^8 ∣ 2^32 by decide)]
    change ((BitVec.ofNat 64 bytes + 128#64) &&& 4294967295#64).setWidth 8 = prefixByte s.regs.rsi
    rw [mask, show prefixByte s.regs.rsi = BitVec.ofNat 8 (128 + bytes) by simp [prefixByte, nz, large, bytes]]
    change (BitVec.ofNat 64 bytes + BitVec.ofNat 64 128).setWidth 8 = _
    rw [← BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le (by decide), Nat.add_comm]

private theorem long {s u : Cpu} (loaded : ImageLoaded s.rip u.mem) (live : u.ms = none)
    (pc : u.rip = s.rip + 30#64) (regs : u.regs = s.regs) (mem : u.mem = s.mem)
    (large : ¬s.regs.rsi.toNat < 128) (back : canonical (s.rip + 62#64) = true)
    (target : canonical (continuation s) = true)
    (apart : Separation s.rip s.regs.rsp s.regs.rdi (lengthBytes s.regs.rsi + 1)) :
    ∃ t, Retires s.rip u
      ([plain s.rip 30 4, plain s.rip 34 4, plain s.rip 38 4, plain s.rip 42 7,
        written s.rip 49 2 s.regs.rdi (prefixByte s.regs.rsi), plain s.rip 51 3, plain s.rip 54 8] ++
        loopTrace s.rip s.regs.rsp s.regs.rsi (lengthBytes s.regs.rsi) (s.regs.rdi + 1#64)) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = s.regs.rdi + BitVec.ofNat 64 (lengthBytes s.regs.rsi + 1) := by
  let base := s.rip
  let n := lengthBytes s.regs.rsi
  let byte := prefixByte s.regs.rsi
  have lu : ¬u.regs.rsi.toNat < 128 := by rwa [regs]
  obtain ⟨v, setup, ip, mv, lv, out, len, sp, count, mark⟩ := long_setup loaded live pc lu
  rw [regs] at out len sp count mark
  have mv' := mv.trans mem
  have loadV : ImageLoaded base v.mem := mv ▸ loaded
  let v1 := step instructions[14]! v
  have e1 : Effect v v1 v.regs (v.rip + 2)
      (v.mem.write v.regs.rdi ((v.regs.get .rax).setWidth 8)) := store v lv .rax 2
  have r1 : Retires base v [written base 49 2 s.regs.rdi byte] v1 :=
    retire_store loadV lv 14 .rax 2 rfl ip _ byte out mark
  have ip1 : v1.rip = base + 51 := by rw [e1.ipEq, ip]; exact add_offset base 49 2
  have m1 : v1.mem = s.mem.write s.regs.rdi byte := by
    have markEq : (v.regs.get .rax).setWidth 8 = byte := mark
    rw [e1.memory, markEq, out, mv']
  have load1 : ImageLoaded base v1.mem := by
    rw [m1]
    exact stable_code (mem ▸ loaded) (fun j hj => by simpa using apart.code 0 (by omega) j hj) byte
  let v2 := step instructions[15]! v1
  have lv1 := e1.live lv
  have e2 : Effect v1 v2 {v1.regs with rdi := v1.regs.rdi + 1} (v1.rip + 3) v1.mem := increment v1 lv1
  have ip2 : v2.rip = base + 54 := by rw [e2.ipEq, ip1]; exact add_offset base 51 3
  have r2 : Retires base v1 [plain base 51 3] v2 := retire_plain load1 lv1 15 ip1 rfl e2
  have m2 : v2.mem = v1.mem := e2.memory
  let v3 := step instructions[16]! v2
  have lv2 := e2.live lv1
  have e3 := initial_count v2 lv2
  have ip3 : v3.rip = base + 62 := by rw [show v3.rip = _ from e3.ipEq, ip2]; exact add_offset base 54 8
  have r3 : Retires base v2 [plain base 54 8] v3 := retire_plain (m2 ▸ load1) lv2 16 ip2 rfl e3
  have g2 : v2.regs = {v.regs with rdi := s.regs.rdi + 1#64} := by simpa [e1.regsEq, out] using e2.regsEq
  have g3 : v3.regs = {v.regs with rdi := s.regs.rdi + 1#64, rcx := bitCount n} := by
    have index : BitVec.ofNat 64 n * 8#64 = bitCount n := by
      change BitVec.ofNat 64 n * BitVec.ofNat 64 8 = BitVec.ofNat 64 (n * 8)
      rw [← BitVec.ofNat_mul]
    simpa [g2, count, index, n] using e3.regsEq
  have out3 : v3.regs.rdi = s.regs.rdi + 1#64 := congrArg Regs.rdi g3
  have sp3 : v3.regs.rsp = s.regs.rsp := by rw [g3]; exact sp
  have len3 : v3.regs.rsi = s.regs.rsi := by rw [g3]; exact len
  have m3 : v3.mem = s.mem.write s.regs.rdi byte := e3.memory.trans (m2.trans m1)
  have same : continuation v3 = continuation s := by
    rw [show continuation v3 = v3.mem.readN v3.regs.rsp 8 from rfl, sp3, m3]
    exact stable_read _ _ _ _ 8 (fun j hj => by simpa using apart.stackSlot 0 (by omega) j hj)
  have next : Separation base v3.regs.rsp v3.regs.rdi n := by rw [sp3, out3]; exact apart.tail
  have positive : n ≠ 0 := by have := lengthBytes_positive s.regs.rsi (by omega); omega
  obtain ⟨t, tail, ret, stack, value⟩ := loop (s := v3) (lengthBytes_bound s.regs.rsi)
    ((e3.memory.trans m2) ▸ load1) (e3.live lv2) (by rw [if_neg positive]; exact ip3)
    (congrArg Regs.rcx g3) back (by rw [same]; exact target) next
  rw [sp3, len3, out3] at tail
  exact ⟨t, setup.trans (r1.trans (r2.trans (r3.trans tail))), ret.trans same,
    by rw [stack, sp3], by rw [value, out3, add_offset s.regs.rdi 1 n, Nat.add_comm]⟩

theorem replay {s : Cpu} (loaded : ImageLoaded s.rip s.mem) (live : s.ms = none)
    (nonzeroTarget : canonical (s.rip + 13#64) = true)
    (longTarget : canonical (s.rip + 30#64) = true) (loopTarget : canonical (s.rip + 62#64) = true)
    (returnTarget : canonical (continuation s) = true)
    (apart : Separation s.rip s.regs.rsp s.regs.rdi (result s).length) :
    ∃ t, Retires s.rip s (callTrace s) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = s.regs.rdi + BitVec.ofNat 64 (result s).length := by
  obtain ⟨u, initial, pc, regs, mem⟩ := test_branch loaded live nonzeroTarget
  have liveU : u.ms = none := (congrArg Cpu.ms initial.frame).symm.trans live
  have loadU : ImageLoaded s.rip u.mem := mem ▸ loaded
  have size := reference_length s.regs.rsi
  change (result s).length = _ at size
  by_cases zero : s.regs.rsi = 0#64
  · have small : s.regs.rsi.toNat < 128 := by rw [zero]; decide
    rw [if_pos small] at size
    obtain ⟨t, tail, ret, stack, value⟩ := zero_path loadU liveU regs mem returnTarget (size ▸ apart)
      (by simpa [zero] using pc) zero
    exact ⟨t, by simpa [callTrace, zero] using initial.trans tail, ret, stack, by simpa [size] using value⟩
  · obtain ⟨v, second, pcV, regsV, memV⟩ :=
      compare_branch loadU liveU (by simpa [zero] using pc) longTarget
    have liveV : v.ms = none := (congrArg Cpu.ms second.frame).symm.trans liveU
    have loadV : ImageLoaded s.rip v.mem := memV ▸ loadU
    rw [regs] at pcV
    by_cases small : s.regs.rsi.toNat < 128
    · rw [if_pos small] at size
      obtain ⟨t, tail, ret, stack, value⟩ := literal_path loadV liveV (regsV.trans regs) (memV.trans mem)
        returnTarget (size ▸ apart) (by simpa [small] using pcV) zero small
      exact ⟨t, by simpa [callTrace, zero, small] using initial.trans (second.trans tail), ret, stack,
        by simpa [size] using value⟩
    · rw [if_neg small] at size
      obtain ⟨t, tail, ret, stack, value⟩ := long loadV liveV (by simpa [small] using pcV)
        (regsV.trans regs) (memV.trans mem) small loopTarget returnTarget (size ▸ apart)
      exact ⟨t, by simpa [callTrace, zero, small] using initial.trans (second.trans tail), ret, stack,
        by simpa [size] using value⟩

end Discv5.RLPUInt.X86_64
