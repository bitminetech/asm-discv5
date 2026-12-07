import Proofs.Discv5StoreBEX86_64
import X86.Theorems

namespace Discv5.StoreBE.X86_64
open X86

private def imageBytes : List UInt8 := Image.x86_64.toList

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range imageBytes.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

/-- The caller/loader provides the linked symbol's 31 instruction bytes. -/
def ImageLoaded (base : Val) (memory : Mem) : Prop := memoryImage base memory = imageBytes

/-- A restricted decoder, fed from live machine memory at the current RIP. -/
def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

private theorem site_decodes : ∀ i : Fin 10,
    offsets[i.val]! < 2 ^ 64 ∧ decode (imageBytes.drop offsets[i.val]!) = some instructions[i.val]! := by
  decide +kernel

theorem fetch_instruction {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (i : Fin 10) (ip : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    fetch base s = some instructions[i.val]! := by
  obtain ⟨bound, known⟩ := site_decodes i
  unfold fetch
  rw [loaded, ip, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound]
  exact known

/-- Instruction-fetch address and architecturally accessed data addresses. -/
structure Observation where
  fetch : Val
  read : Option (Val × Nat) := none
  write : Option Val := none
  deriving DecidableEq

private def observe (s : Cpu) (i : Instr) : Observation :=
  match i.op with
  | .mov .b (.mem { base := some .rdi, .. }) (.reg .rax) =>
    ⟨s.rip, none, some s.regs.rdi⟩
  | .ret => ⟨s.rip, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, none, none⟩

inductive Retires (base : Val) : List Observation → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Retires base [] s s
  | next {s final : Cpu} {inst : Instr} {trace : List Observation} :
      s.ms = none → fetch base s = some inst → Retires base trace (step inst s) final →
      Retires base (observe s inst :: trace) s final

theorem Retires.unique {base : Val} {s t u : Cpu} {left right : List Observation}
    (first : Retires base left s t) (other : Retires base right s u)
    (count : left.length = right.length) : t = u ∧ left = right := by
  induction first generalizing right u with
  | stop =>
    cases other with
    | stop => exact ⟨rfl, rfl⟩
    | next => simp at count
  | next _ fetchA _ ih =>
    cases other with
    | stop => simp at count
    | next _ fetchB tail =>
      have inst := Option.some.inj (fetchA.symm.trans fetchB)
      subst inst
      obtain ⟨endState, events⟩ := ih tail (by simpa using count)
      exact ⟨endState, congrArg (fun rest => _ :: rest) events⟩

private theorem Retires.append {base : Val} {a b c : Cpu} {left right : List Observation}
    (first : Retires base left a b) (rest : Retires base right b c) :
    Retires base (left ++ right) a c := by
  induction first with
  | stop => exact rest
  | next running found _ ih => exact .next running found (ih rest)

private def runAt (i : Fin 10) (s : Cpu) := step instructions[i.val]! s

private theorem runSite {base : Val} {s : Cpu} (i : Fin 10) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (ip : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    Retires base [observe s instructions[i.val]!] s (runAt i s) :=
  .next running (fetch_instruction loaded i ip) (.stop _)

private theorem test_effect (s : Cpu) (running : s.ms = none) :
    let t := runAt 1 s
    t.rip = s.rip + 3#64 ∧ t.mem = s.mem ∧ t.regs = s.regs ∧ t.ms = none := by
  simp [runAt, instructions, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

private theorem jump_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip - 20#64) = true) :
    runAt 8 s = { s with rip := s.rip - 20#64 } := by
  have destination : s.rip + BitVec.ofNat 64 2 + (-22#64) = s.rip - 20#64 := by
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have canonicalJump := destination.symm ▸ target
  change step ⟨.jmp (.rel (-22#64)), 2⟩ s = _
  rw [step_jmp_rel (-22#64) running canonicalJump, destination]

private def neutral (base : Val) (offset : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 offset, none, none⟩

private def roundTrace (base pointer : Val) : List Observation :=
  [neutral base 8, neutral base 11, neutral base 13, neutral base 17, neutral base 20,
    ⟨base + 23#64, none, some pointer⟩, neutral base 25, neutral base 28]

private def exitTrace (base stack : Val) : List Observation :=
  [neutral base 8, neutral base 11, ⟨base + 30#64, some (stack, 8), none⟩]

def loopTrace (base stack : Val) : Nat → Val → List Observation
  | 0, _ => exitTrace base stack
  | n + 1, ptr => roundTrace base ptr ++ loopTrace base stack n (ptr + 1#64)

def publicTrace (base stack : Val) (n : Nat) (ptr : Val) : List Observation :=
  neutral base 0 :: loopTrace base stack n ptr

private theorem write_preservesImage {base ptr : Val} {memory : Mem} (loaded : ImageLoaded base memory)
    (apart : ∀ j, j < 31 → base + BitVec.ofNat 64 j ≠ ptr) (byte : BitVec 8) :
    ImageLoaded base (memory.write ptr byte) := by
  unfold ImageLoaded memoryImage at *
  rw [← loaded]
  apply List.map_congr_left
  intro i member
  have valid := List.mem_range.mp member
  rw [Mem.read_write_ne _ _ _ _ (apart i valid)]

private theorem observeSite {s : Cpu} {base : Val} (i : Fin 10)
    (ip : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    observe s instructions[i.val]! =
      observe { s with rip := base + BitVec.ofNat 64 offsets[i.val]! } instructions[i.val]! := by
  unfold observe
  split <;> simp [ip]

private def loopHead (s : Cpu) : Cpu := runAt 2 (runAt 1 s)

private def round (s : Cpu) : Cpu :=
  runAt 8 (runAt 7 (runAt 6 (runAt 5 (runAt 4 (runAt 3 (loopHead s))))))

private theorem round_effect {base : Val} {s : Cpu} {n : Nat}
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (ip : s.rip = base + 8#64) (bound : n < 8) (count : s.regs.rcx = bitCount (n + 1))
    (exitAddress : canonical (base + 30#64) = true)
    (headAddress : canonical (base + 8#64) = true)
    (apart : ∀ j, j < 31 → base + BitVec.ofNat 64 j ≠ s.regs.rdi) :
    let t := round s
    Retires base (roundTrace base s.regs.rdi) s t ∧
    t.rip = s.rip ∧ t.ms = none ∧
    t.mem = s.mem.write s.regs.rdi (byteAt s.regs.rsi n) ∧
    t.regs = { s.regs with
      rax := s.regs.rsi >>> ((bitCount n).toNat % 64),
      rcx := bitCount n, rdi := s.regs.rdi + 1 } := by
  let s1 := runAt 1 s
  let s2 := loopHead s
  let s3 := runAt 3 s2
  let s4 := runAt 4 s3
  let s5 := runAt 5 s4
  let s6 := runAt 6 s5
  let s7 := runAt 7 s6
  let s8 := runAt 8 s7
  have aliveCount : s.regs.rcx ≠ 0#64 := by
    rw [count]
    exact fun h => (Nat.succ_ne_zero _) ((count_zero_iff _ (by omega)).mp h)
  have exitTarget : canonical (s.rip + 22#64) = true := by
    rw [ip, BitVec.add_assoc]
    exact exitAddress
  obtain ⟨ip1, mem1, _, live1⟩ := test_effect s running
  obtain ⟨ip2, regs2, mem2, live2⟩ := branch_effect s running exitTarget
  change s2.rip = _ at ip2
  rw [if_neg aliveCount] at ip2
  change s1.mem = s.mem at mem1
  change s1.ms = none at live1
  have ip1' : s1.rip = base + 11#64 := by rw [ip1, ip, BitVec.add_assoc]; rfl
  change s2.mem = s.mem at mem2
  change s2.ms = none at live2
  change s2.regs = s.regs at regs2
  have ip2' : s2.rip = base + 13#64 := by rw [ip2, ip, BitVec.add_assoc]; rfl
  obtain ⟨regs3, ip3, mem3, live3⟩ := decrement_effect s2 live2
  change s3.mem = s2.mem at mem3
  change s3.ms = none at live3
  change s3.regs = { s2.regs with rcx := s2.regs.rcx - 8 } at regs3
  change s3.rip = s2.rip + 4#64 at ip3
  have ip3' : s3.rip = base + 17#64 := by rw [ip3, ip2', BitVec.add_assoc]; rfl
  obtain ⟨regs4, ip4, mem4, live4⟩ := copy_effect s3 live3
  change s4.mem = s3.mem at mem4
  change s4.ms = none at live4
  change s4.regs = { s3.regs with rax := s3.regs.rsi } at regs4
  change s4.rip = s3.rip + 3#64 at ip4
  have ip4' : s4.rip = base + 20#64 := by rw [ip4, ip3', BitVec.add_assoc]; rfl
  obtain ⟨regs5, ip5, mem5, live5⟩ := shift_effect s4 live4
  change s5.mem = s4.mem at mem5
  change s5.ms = none at live5
  change s5.regs = { s4.regs with rax := s4.regs.rax >>> (s4.regs.rcx.toNat % 64) } at regs5
  change s5.rip = s4.rip + 3#64 at ip5
  have ip5' : s5.rip = base + 23#64 := by rw [ip5, ip4', BitVec.add_assoc]; rfl
  obtain ⟨mem6, ip6, regs6, live6⟩ := store_effect s5 live5
  change s6.mem = s5.mem.write s5.regs.rdi (s5.regs.rax.setWidth 8) at mem6
  change s6.ms = none at live6
  change s6.regs = s5.regs at regs6
  change s6.rip = s5.rip + 2#64 at ip6
  have ip6' : s6.rip = base + 25#64 := by rw [ip6, ip5', BitVec.add_assoc]; rfl
  obtain ⟨regs7, ip7, mem7, live7⟩ := increment_effect s6 live6
  change s7.mem = s6.mem at mem7
  change s7.ms = none at live7
  change s7.regs = { s6.regs with rdi := s6.regs.rdi + 1 } at regs7
  change s7.rip = s6.rip + 3#64 at ip7
  have ip7' : s7.rip = base + 28#64 := by rw [ip7, ip6', BitVec.add_assoc]; rfl
  have back : s7.rip - 20#64 = s.rip := by
    rw [ip7', ip, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have jump := jump_effect s7 live7 (back.symm ▸ ip.symm ▸ headAddress)
  have oldMem5 : s5.mem = s.mem := mem5.trans (mem4.trans (mem3.trans mem2))
  have ptr5 : s5.regs.rdi = s.regs.rdi := by
    rw [regs5, regs4, regs3, regs2]
  have value4 : s4.regs.rax = s.regs.rsi := by rw [regs4, regs3, regs2]
  have count4 : s4.regs.rcx = bitCount n := by
    rw [regs4, regs3, regs2]
    change s.regs.rcx - 8 = _
    rw [count, decrement_count]
  have written : s6.mem = s.mem.write s.regs.rdi (byteAt s.regs.rsi n) := by
    rw [mem6, oldMem5, ptr5, regs5]
    change s.mem.write s.regs.rdi ((s4.regs.rax >>> (s4.regs.rcx.toNat % 64)).truncate 8) = _
    rw [value4, count4, shifted_byte _ _ bound]
  have keepLoaded : ImageLoaded base s6.mem := by
    rw [written]
    exact write_preservesImage loaded apart _
  have step1 := runSite (base := base) 1 loaded running ip
  have step2 := runSite (base := base) 2 (by rwa [mem1]) live1 ip1'
  have step3 := runSite (base := base) 3 (by rwa [mem2]) live2 ip2'
  have step4 := runSite (base := base) 4 (by rwa [mem3, mem2]) live3 ip3'
  have step5 := runSite (base := base) 5 (by rwa [mem4, mem3, mem2]) live4 ip4'
  have step6 := runSite (base := base) 6 (by rwa [oldMem5]) live5 ip5'
  have step7 := runSite (base := base) 7 keepLoaded live6 ip6'
  have step8 := runSite (base := base) 8 (by rwa [mem7]) live7 ip7'
  have a1 : observe s instructions[1]! = neutral base 8 := observeSite 1 ip
  change Retires base [observe s instructions[1]!] s s1 at step1
  rw [a1] at step1
  have a2 : observe s1 instructions[2]! = neutral base 11 := observeSite 2 ip1'
  change Retires base [observe s1 instructions[2]!] s1 s2 at step2
  rw [a2] at step2
  have a3 : observe s2 instructions[3]! = neutral base 13 := observeSite 3 ip2'
  change Retires base [observe s2 instructions[3]!] s2 s3 at step3
  rw [a3] at step3
  have a4 : observe s3 instructions[4]! = neutral base 17 := observeSite 4 ip3'
  change Retires base [observe s3 instructions[4]!] s3 s4 at step4
  rw [a4] at step4
  have a5 : observe s4 instructions[5]! = neutral base 20 := observeSite 5 ip4'
  change Retires base [observe s4 instructions[5]!] s4 s5 at step5
  rw [a5] at step5
  have a6 : observe s5 instructions[6]! = ⟨base + 23#64, none, some s.regs.rdi⟩ := by
    have site := observeSite 6 ip5'
    change observe s5 instructions[6]! = ⟨base + 23#64, none, some s5.regs.rdi⟩ at site
    simpa only [ptr5] using site
  change Retires base [observe s5 instructions[6]!] s5 s6 at step6
  rw [a6] at step6
  have a7 : observe s6 instructions[7]! = neutral base 25 := observeSite 7 ip6'
  change Retires base [observe s6 instructions[7]!] s6 s7 at step7
  rw [a7] at step7
  have a8 : observe s7 instructions[8]! = neutral base 28 := observeSite 8 ip7'
  change Retires base [observe s7 instructions[8]!] s7 s8 at step8
  rw [a8] at step8
  have trace : Retires base (roundTrace base s.regs.rdi) s s8 :=
    step1.append (step2.append (step3.append (step4.append
      (step5.append (step6.append (step7.append step8))))))
  change Retires base _ s s8 ∧ s8.rip = _ ∧ s8.ms = _ ∧ s8.mem = _ ∧ s8.regs = _
  refine ⟨trace, ?_⟩
  change s8 = { s7 with rip := s7.rip - 20#64 } at jump
  rw [jump]
  refine ⟨back, live7, mem7.trans written, ?_⟩
  rw [regs7, regs6, regs5, value4, count4, regs4, regs3, regs2]
  change _ = _
  rw [count, decrement_count]

private def executeLoop : Nat → Cpu → Cpu
  | 0, s => runAt 9 (loopHead s)
  | n + 1, s => executeLoop n (round s)

def executeCall (s : Cpu) : Cpu := executeLoop s.regs.rdx.toNat (runAt 0 s)

def writeBytes (memory : Mem) (pointer : Val) : List (BitVec 8) → Mem
  | [] => memory
  | b :: bs => writeBytes (memory.write pointer b) (pointer + 1#64) bs

/-- The output footprint is disjoint from the exact code and the eight-byte return slot.
Validity, write grants, and canonical data placement are caller obligations outside
the pinned x86 model's total-memory interface. -/
structure Separation (base stack pointer : Val) (n : Nat) : Prop where
  code : ∀ i, i < n → ∀ j, j < 31 →
    base + BitVec.ofNat 64 j ≠ pointer + BitVec.ofNat 64 i
  returnSlot : ∀ i, i < n → ∀ j, j < 8 →
    stack + BitVec.ofNat 64 j ≠ pointer + BitVec.ofNat 64 i

private theorem Separation.tail {base stack pointer : Val} {n : Nat}
    (h : Separation base stack pointer (n + 1)) :
    Separation base stack (pointer + 1#64) n := by
  have offset (i : Nat) : pointer + 1#64 + BitVec.ofNat 64 i = pointer + BitVec.ofNat 64 (1 + i) := by
    rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  constructor
  · intro i valid j code
    rw [offset]
    exact h.code (1 + i) (by omega) j code
  · intro i valid j stack
    rw [offset]
    exact h.returnSlot (1 + i) (by omega) j stack

private theorem readN_write_disjoint (memory : Mem) (pointer address : Val) (byte : BitVec 8) (n : Nat)
    (apart : ∀ i, i < n → address + BitVec.ofNat 64 i ≠ pointer) :
    (memory.write pointer byte).readN address n = memory.readN address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have tail : ∀ i, i < n → address + 1#64 + BitVec.ofNat 64 i ≠ pointer := by
      intro i valid
      rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact apart (1 + i) (by omega)
    have front : address ≠ pointer := by simpa using apart 0 (by omega)
    simp only [Mem.readN, Mem.read_write_ne _ _ _ _ front]
    exact congrArg (fun word : Val => (word <<< 8) ||| (memory.read address).setWidth 64)
      (ih (address + 1#64) tail)

/-- All general-purpose registers except the three scratch registers and RSP.
The return operation advances RSP exactly once. -/
def keptRegs (r : Regs) : Regs := { r with rax := 0, rcx := 0, rdi := 0, rsp := 0 }

private theorem exit_effect {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (ip : s.rip = base + 8#64) (exhausted : s.regs.rcx = 0#64)
    (exitAddress : canonical (base + 30#64) = true)
    (returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let t := executeLoop 0 s
    Retires base (exitTrace base s.regs.rsp) s t ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ keptRegs t.regs = keptRegs s.regs := by
  let s1 := runAt 1 s
  let s2 := loopHead s
  let t := runAt 9 s2
  obtain ⟨ip1, mem1, _, live1⟩ := test_effect s running
  have exitTarget : canonical (s.rip + 22#64) = true := by
    rw [ip, BitVec.add_assoc]
    exact exitAddress
  obtain ⟨ip2, regs2, mem2, live2⟩ := branch_effect s running exitTarget
  change s2.rip = _ at ip2
  change s2.regs = s.regs at regs2
  change s2.mem = s.mem at mem2
  change s2.ms = none at live2
  have ip1' : s1.rip = base + 11#64 := by rw [ip1, ip, BitVec.add_assoc]; rfl
  have ip2' : s2.rip = base + 30#64 := by rw [ip2, if_pos exhausted, ip, BitVec.add_assoc]; rfl
  have target : canonical (s2.mem.readSize .q s2.regs.rsp) = true := by rwa [mem2, regs2]
  obtain ⟨ipT, memT, regsT, liveT⟩ := return_effect s2 live2 target
  change t.rip = _ at ipT
  change t.mem = _ at memT
  change t.regs = _ at regsT
  change t.ms = _ at liveT
  have step1 := runSite (base := base) 1 loaded running ip
  have step2 := runSite (base := base) 2 (by rwa [mem1]) live1 ip1'
  have step3 := runSite (base := base) 9 (by rwa [mem2]) live2 ip2'
  have a1 : observe s instructions[1]! = neutral base 8 := observeSite 1 ip
  have a2 : observe s1 instructions[2]! = neutral base 11 := observeSite 2 ip1'
  have a3 : observe s2 instructions[9]! = ⟨base + 30#64, some (s.regs.rsp, 8), none⟩ := by
    have site := observeSite 9 ip2'
    change observe s2 instructions[9]! = ⟨base + 30#64, some (s2.regs.rsp, 8), none⟩ at site
    simpa only [regs2] using site
  change Retires base [observe s instructions[1]!] s s1 at step1
  change Retires base [observe s1 instructions[2]!] s1 s2 at step2
  change Retires base [observe s2 instructions[9]!] s2 t at step3
  rw [a1] at step1
  rw [a2] at step2
  rw [a3] at step3
  change Retires base _ s t ∧ t.rip = _ ∧ t.ms = _ ∧ t.mem = _ ∧ t.regs.rsp = _ ∧ _
  refine ⟨step1.append (step2.append step3), ?_, liveT, memT.trans mem2, ?_, ?_⟩
  · rw [ipT, regs2, mem2]
  · rw [regsT, regs2]
    rfl
  · change keptRegs t.regs = _
    rw [regsT, regs2]
    rfl

private theorem loop_effect {base : Val} {s : Cpu} {n : Nat}
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (ip : s.rip = base + 8#64) (bound : n ≤ 8) (count : s.regs.rcx = bitCount n)
    (exitAddress : canonical (base + 30#64) = true)
    (headAddress : canonical (base + 8#64) = true)
    (returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (apart : Separation base s.regs.rsp s.regs.rdi n) :
    let t := executeLoop n s
    Retires base (loopTrace base s.regs.rsp n s.regs.rdi) s t ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
    t.mem = writeBytes s.mem s.regs.rdi (encode s.regs.rsi n) ∧
    t.regs.rsp = s.regs.rsp + 8#64 ∧ keptRegs t.regs = keptRegs s.regs := by
  induction n generalizing s with
  | zero => exact exit_effect loaded running ip count exitAddress returnAddress
  | succ n ih =>
    let next := round s
    have codeApart : ∀ j, j < 31 → base + BitVec.ofNat 64 j ≠ s.regs.rdi := by
      simpa using apart.code 0 (by omega)
    have stackApart : ∀ j, j < 8 → s.regs.rsp + BitVec.ofNat 64 j ≠ s.regs.rdi := by
      simpa using apart.returnSlot 0 (by omega)
    obtain ⟨first, nextIP, nextLive, mem, regs⟩ :=
      round_effect loaded running ip (by omega) count exitAddress headAddress codeApart
    have stack : next.regs.rsp = s.regs.rsp := by rw [regs]
    have pointer : next.regs.rdi = s.regs.rdi + 1#64 := by rw [regs]; rfl
    have value : next.regs.rsi = s.regs.rsi := by rw [regs]
    have remaining : next.regs.rcx = bitCount n := by rw [regs]
    have nextLoaded : ImageLoaded base next.mem := by
      rw [mem]
      exact write_preservesImage loaded codeApart _
    have nextApart : Separation base next.regs.rsp next.regs.rdi n := by
      rw [stack, pointer]
      exact apart.tail
    have retValue : next.mem.readSize .q next.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [stack, mem]
      apply readN_write_disjoint
      exact stackApart
    obtain ⟨steps, finalIP, finalLive, finalMem, finalStack, finalSaved⟩ :=
      ih nextLoaded nextLive (nextIP.trans ip) (by omega) remaining
        (retValue.symm ▸ returnAddress) nextApart
    rw [stack, pointer] at steps
    refine ⟨first.append steps, finalIP.trans retValue, finalLive, ?_, finalStack.trans ?_,
      finalSaved.trans ?_⟩
    · change (executeLoop n next).mem = _
      rw [finalMem, mem, pointer, value]
      rfl
    · rw [stack]
    · rw [regs]
      rfl

private theorem writeBytes_frame (memory : Mem) (pointer addr : Val) (bytes : List (BitVec 8))
    (outside : ∀ i, i < bytes.length → addr ≠ pointer + BitVec.ofNat 64 i) :
    (writeBytes memory pointer bytes).read addr = memory.read addr := by
  induction bytes generalizing memory pointer with
  | nil => rfl
  | cons b bs ih =>
    have head : addr ≠ pointer := by simpa using outside 0 (by simp)
    have tail (i : Nat) (valid : i < bs.length) : addr ≠ pointer + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact outside (1 + i) (by simp; omega)
    simp only [writeBytes, ih _ _ tail, Mem.read_write_ne _ _ _ _ head]

private theorem loopTrace_length (base stack : Val) (n : Nat) (pointer : Val) :
    (loopTrace base stack n pointer).length = 8 * n + 3 := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih => simp [loopTrace, roundTrace, ih]; omega

/-- Fetched x86-64 execution through the native return. The only observed read
is the existing return slot. The stores write the reference encoding, and
the full trace depends on the code location, stack, count, and output pointer. -/
theorem fetchedCall_effect {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (running : s.ms = none) (entry : s.rip = base)
    (bound : s.regs.rdx.toNat ≤ 8)
    (headAddress : canonical (base + 8#64) = true)
    (exitAddress : canonical (base + 30#64) = true)
    (returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (apart : Separation base s.regs.rsp s.regs.rdi s.regs.rdx.toNat) :
    let n := s.regs.rdx.toNat
    let trace := publicTrace base s.regs.rsp n s.regs.rdi
    let t := executeCall s
    Retires base trace s t ∧ trace.length = 8 * n + 4 ∧ trace.length ≤ 68 ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
    t.regs.rsp = s.regs.rsp + 8#64 ∧ keptRegs t.regs = keptRegs s.regs ∧
    t.mem = writeBytes s.mem s.regs.rdi (encode s.regs.rsi n) ∧
    (∀ a, (∀ i, i < n → a ≠ s.regs.rdi + BitVec.ofNat 64 i) → t.mem.read a = s.mem.read a) := by
  let next := runAt 0 s
  obtain ⟨regs, ip, memory, live⟩ := initial_effect s running
  change next.regs = _ at regs
  change next.rip = _ at ip
  change next.mem = _ at memory
  change next.ms = _ at live
  have nIP : next.rip = base + 8#64 := by rw [ip, entry]
  have count : next.regs.rcx = bitCount s.regs.rdx.toNat := by rw [regs]
  have init := runSite (base := base) 0 loaded running (by change s.rip = base + 0#64; simpa using entry)
  have event : observe s instructions[0]! = neutral base 0 :=
    observeSite 0 (by change s.rip = base + 0#64; simpa using entry)
  change Retires base [observe s instructions[0]!] s next at init
  rw [event] at init
  obtain ⟨rest, finalIP, finalLive, finalMem, finalStack, finalRegs⟩ :=
    loop_effect (by rwa [memory]) live nIP bound count exitAddress headAddress
      (by rwa [memory, regs]) (by rwa [regs])
  rw [regs] at rest finalIP finalMem finalStack finalRegs
  have traceLength : (publicTrace base s.regs.rsp s.regs.rdx.toNat s.regs.rdi).length =
      8 * s.regs.rdx.toNat + 4 := by simp [publicTrace, loopTrace_length]
  refine ⟨init.append rest, traceLength, by rw [traceLength]; omega, ?_, finalLive,
    finalStack, finalRegs, ?_, ?_⟩
  · rw [memory] at finalIP
    exact finalIP
  · rw [memory] at finalMem
    exact finalMem
  · intro addr outside
    change (executeLoop s.regs.rdx.toNat next).mem.read addr = _
    rw [finalMem, memory]
    exact writeBytes_frame _ _ _ _ (by simpa using outside)

/-- Non-GPR architecture kept across the call, plus the pinned model's
undefined-flag oracle stream. Its consumption cursor may advance. -/
def keptExtras (s : Cpu) :=
  (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df, s.oracle.bits)

set_option maxHeartbeats 2000000 in
private theorem shift_df (k : ShiftKind) (sz : Size) (a r : Val) (n : Nat)
    (cf ofl af : Bool) (f : Flags) : (Flags.shiftFlags k sz a r n cf ofl af f).df = f.df := rfl

private theorem runAt_keeps (i : Fin 10) (s : Cpu) :
    keptExtras (runAt i s) = keptExtras s := by
  have sites : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
  obtain ⟨v, valid⟩ := i
  simp only at sites
  rcases sites with h | h | h | h | h | h | h | h | h | h <;> subst v <;>
    cases status : s.ms <;>
    simp [runAt, instructions, step, Cpu.stopped, Op.lockIllegal, status, keptExtras,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setRip,
      Cpu.setRipChecked, Cpu.halt, Cpu.setFlags, Cpu.setReg, Cpu.undefBit, Cpu.writeMem,
      Oracle.draw, Flags.logic, Flags.inc, Flags.sub, Flags.fromResult]
  all_goals split <;> simp_all
  all_goals first | exact shift_df _ _ _ _ _ _ _ _ _ | split <;> simp_all

private theorem loop_keeps (s : Cpu) (n : Nat) :
    keptExtras (executeLoop n s) = keptExtras s := by
  induction n generalizing s with
  | zero =>
    change keptExtras (runAt 9 (runAt 2 (runAt 1 s))) = _
    simp only [runAt_keeps]
  | succ n ih =>
    rw [executeLoop, ih]
    unfold round loopHead
    simp only [runAt_keeps]

theorem executeCall_keeps (s : Cpu) : keptExtras (executeCall s) = keptExtras s := by
  unfold executeCall
  rw [loop_keeps, runAt_keeps]

end Discv5.StoreBE.X86_64
