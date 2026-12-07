import Proofs.Discv5ENRTextDecodeX86_64Step

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_write_word)

def saves : List GPR := [.rbx,.rbp,.r12,.r13,.r14,.r15]

def wordAddress (s : Cpu) (i : Nat) : Address :=
  s.regs.rsp - BitVec.ofNat 64 (8*(i+1))

def spillTrace (s : Cpu) : List Access :=
  ((List.range 6).map fun i =>
    writing s.rip offsets[i]! instructions[i]!.len (wordAddress s i) 8 (s.regs.get saves[i]!))
  ++ [plain s.rip 10 4]

def span (r : Region) (addr : Address) (n : Nat) : Prop :=
  ∀ i < n, r.Contains (addr + BitVec.ofNat 64 i)

theorem stack_valid {s : Cpu} (entry : Entry s) : (stackExtent s).Valid := by
  have lo := entry.stackLower
  have hi := entry.stackUpper
  have max := s.regs.rsp.isLt
  unfold stackExtent Region.Valid
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem saved_range {s : Cpu} (entry : Entry s) (i : Nat) (small : i < 6) :
    span (stackExtent s) (wordAddress s i) 8 := by
  intro j hj
  have low := entry.stackLower
  have eq : wordAddress s i + BitVec.ofNat 64 j =
      (stackExtent s).base + BitVec.ofNat 64 (56 - 8*(i+1)+j) := by
    have h : 56 = 8*(i+1) + (56 - 8*(i+1)) := by omega
    unfold wordAddress stackExtent
    change s.regs.rsp - BitVec.ofNat 64 (8*(i+1)) + BitVec.ofNat 64 j =
      s.regs.rsp - BitVec.ofNat 64 56 + BitVec.ofNat 64 (56 - 8*(i+1)+j)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    rw [show BitVec.ofNat 64 56 = BitVec.ofNat 64 (8*(i+1)) + BitVec.ofNat 64 (56 - 8*(i+1)) from by
      rw [← BitVec.ofNat_add,← h]]
    rw [← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [eq]
  exact offset_in (stack_valid entry) (by change _ < 64; omega)

theorem return_range {s : Cpu} (entry : Entry s) : span (stackExtent s) s.regs.rsp 8 := by
  intro j hj
  have h : s.regs.rsp + BitVec.ofNat 64 j = (stackExtent s).base + BitVec.ofNat 64 (56+j) := by
    change s.regs.rsp + BitVec.ofNat 64 j = s.regs.rsp - 56#64 + BitVec.ofNat 64 (56+j)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [h]
  exact offset_in (stack_valid entry) (by change _ < 64; omega)

theorem save_image {s : Cpu} (entry : Entry s) {m : Mem} (loaded : ImageLoaded s.rip m)
    {i : Nat} (small : i < 6) (value : Address) :
    ImageLoaded s.rip (m.writeN (wordAddress s i) value 8) := by
  apply image_after_write loaded
  intro a ha b hb overlap
  have codeHere := offset_in entry.codeExtent ha
  have stackHere := saved_range entry i small b hb
  exact (entry.stackCodeSeparate _ codeHere) (overlap ▸ stackHere)

theorem save_keeps_text {s : Cpu} (entry : Entry s) {m : Mem} {i n : Nat} (small : i < 6)
    (value addr : Address) (grant : span (textRegion s) addr n) :
    (m.writeN (wordAddress s i) value 8).readN addr n = m.readN addr n := by
  apply word_read_unchanged
  intro j hj k hk collision
  exact (entry.stackTextSeparate _ (grant j hj)) (collision ▸ saved_range entry i small k hk)

theorem save_keeps_size {s : Cpu} (entry : Entry s) {m : Mem} {i : Nat} (small : i < 6)
    (value : Address) :
    (m.writeN (wordAddress s i) value 8).readN (record s) 8 = m.readN (record s) 8 := by
  apply word_read_unchanged
  intro j hj k hk collision
  have inside : (recordRegion s).Contains (record s + BitVec.ofNat 64 j) :=
    offset_in entry.outputExtent (by change _ < max 24 (size s).toNat; omega)
  exact (entry.stackRecordSeparate _ inside) (collision ▸ saved_range entry i small k hk)

theorem save_different {s : Cpu} (entry : Entry s) {i j : Nat}
    (first : i < 6) (second : j < 6) (distinct : i ≠ j)
    (a b : Nat) (ha : a < 8) (hb : b < 8) :
    wordAddress s i + BitVec.ofNat 64 a ≠ wordAddress s j + BitVec.ofNat 64 b := by
  have low := entry.stackLower
  have hi := entry.stackUpper
  have usize := s.regs.rsp.isLt
  intro collide
  have eq := congrArg BitVec.toNat collide
  simp only [wordAddress, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at eq
  omega

theorem save_keeps_return {s : Cpu} (entry : Entry s) {m : Mem} {i : Nat} (small : i < 6)
    (value : Address) :
    (m.writeN (wordAddress s i) value 8).readN s.regs.rsp 8 = m.readN s.regs.rsp 8 := by
  apply word_read_unchanged
  intro j hj k hk collide
  have low := entry.stackLower
  have hi := entry.stackUpper
  have usize := s.regs.rsp.isLt
  have eq := congrArg BitVec.toNat collide
  simp only [wordAddress, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at eq
  omega

theorem pushed_word {s : Cpu} (entry : Entry s) {i j : Nat} (hi : i < 6) (hj : j < 6) (ne : i ≠ j)
    (m : Mem) (value : Address) :
    (m.writeN (wordAddress s i) value 8).readN (wordAddress s j) 8 = m.readN (wordAddress s j) 8 :=
  word_read_unchanged fun a ha b hb => save_different entry hj hi (Ne.symm ne) a b ha hb

theorem save_effect {s : Cpu} (entry : Entry s) {u : Cpu} {i : Nat} (small : i < 6)
    (start : Cursor s.rip ⟨i,by omega⟩ u) (stackPtr : u.regs.rsp = s.regs.rsp - BitVec.ofNat 64 (8 * i))
    (regSaved : u.regs.get saves[i]! = s.regs.get saves[i]!) :
    let addr := wordAddress s i
    let value := s.regs.get saves[i]!
    let after := { (update u .rsp addr (sitePC s.rip ⟨i+1,by omega⟩)) with mem := u.mem.writeN addr value 8 }
    Retires s.rip u [writing s.rip offsets[i]! instructions[i]!.len addr 8 value] after ∧
      Cursor s.rip ⟨i+1,by omega⟩ after := by
  let here : Fin 119 := ⟨i,by omega⟩
  let there : Fin 119 := ⟨i+1,by omega⟩
  let len := instructions[i]!.len
  have decoded : instructionAt here = ⟨.push .q (.reg saves[i]!), len⟩ := by
    have c : ∀ j : Fin 6, instructions[j.val]! = ⟨.push .q (.reg saves[j.val]!), instructions[j.val]!.len⟩ := by decide +kernel
    exact c ⟨i,small⟩
  have advance : u.rip + BitVec.ofNat 64 len = sitePC s.rip there := by
    apply rip_advance start
    have c : ∀ j : Fin 6, offsets[j.val]! + instructions[j.val]!.len = offsets[j.val+1]! := by decide +kernel
    exact c ⟨i,small⟩
  have address : u.regs.rsp - 8#64 = wordAddress s i := by
    rw [stackPtr,wordAddress,show 8*(i+1)=8*i+8 by omega, BitVec.ofNat_add,← BitVec.sub_sub]
  have img := save_image entry start.loaded small (s.regs.get saves[i]!)
  have grant : ImageLoaded s.rip (u.mem.writeN (u.regs.rsp - 8#64) (u.regs.get saves[i]!) 8) := by
    rwa [address,regSaved]
  have run := push_step start saves[i]! len decoded advance grant
  dsimp only at run ⊢
  rw [address,regSaved] at run
  exact run

def preserveSpill (s t : Cpu) (n : Nat) : Prop :=
  t.regs = s.regs.set .rsp (s.regs.rsp - BitVec.ofNat 64 (8*n)) ∧
    (∀ i < n, t.mem.readN (wordAddress s i) 8 = s.regs.get saves[i]!) ∧
    t.mem.readN s.regs.rsp 8 = continuation s ∧
    (∀ addr, ¬(stackExtent s).Contains addr → t.mem.read addr = s.mem.read addr)

private theorem nonSP (i : Nat) (small : i < 6) : saves[i]! ≠ .rsp := by
  have h : ∀ j : Fin 6, saves[j.val]! ≠ .rsp := by decide +kernel
  exact h ⟨i,small⟩

private theorem advance_rsp (registers : Regs) (v w : Address) :
    (registers.set .rsp v).set .rsp w = registers.set .rsp w := rfl

theorem save_prefix {s : Cpu} (entry : Entry s) (n : Nat) (bound : n ≤ 6) :
    ∃ t, Retires s.rip s ((List.range n).map fun i =>
      writing s.rip offsets[i]! instructions[i]!.len (wordAddress s i) 8 (s.regs.get saves[i]!)) t ∧
      Cursor s.rip ⟨n,by omega⟩ t ∧ preserveSpill s t n := by
  induction n with
  | zero =>
    have loaded : Cursor s.rip 0 s := ⟨entry.loaded,entry.live,by simp [sitePC,offsets]⟩
    exact ⟨s,.done _,loaded,⟨by simp [Regs.set],fun i hi => by omega,rfl,fun _ _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨u, ru, cu, registers, words, returnAddress, others⟩ := ih (by omega)
    have rsp : u.regs.rsp = s.regs.rsp - BitVec.ofNat 64 (8*n) := by rw [registers]; rfl
    have saved : u.regs.get saves[n]! = s.regs.get saves[n]! := by
      rw [registers,Regs.get_set_ne _ _ _ _ (Ne.symm (nonSP n (by omega)))]
    obtain ⟨rv,cv⟩ := save_effect entry (i:=n) (by omega) cu rsp saved
    let addr := wordAddress s n
    let v := s.regs.get saves[n]!
    let t := { (update u .rsp addr (sitePC s.rip ⟨n+1,by omega⟩)) with mem := u.mem.writeN addr v 8 }
    refine ⟨t,?_,cv,?_,?_,?_,?_⟩
    · rw [List.range_succ, List.map_append]
      exact ru.trans rv
    · change u.regs.set .rsp addr = _
      rw [registers,advance_rsp]
      rfl
    · intro i hi
      by_cases current : i = n
      · subst i
        exact read_write_word u.mem addr v
      · exact (pushed_word entry (i:=n) (j:=i) (by omega) (by omega) (Ne.symm current) u.mem v).trans (words i (by omega))
    · exact (save_keeps_return entry (m:=u.mem) (i:=n) (by omega) v).trans returnAddress
    · intro a outside
      change (u.mem.writeN addr v 8).read a = s.mem.read a
      rw [Discv5.Bucket.X86_64.writeN_outside,others a outside]
      intro i hi collide
      exact outside (collide.symm ▸ saved_range entry n (by omega) i hi)

private theorem reserve_local {base : Address} {s : Cpu} (start : Cursor base 6 s) :
    let t := updateFlags s .rsp (s.regs.rsp - 8#64) (Flags.sub .q s.regs.rsp 8#64 s.flags) (sitePC base 7)
    Retires base s [plain base 10 4] t ∧ Cursor base 7 t := by
  let t := updateFlags s .rsp (s.regs.rsp - 8#64) (Flags.sub .q s.regs.rsp 8#64 s.flags) (sitePC base 7)
  have evaluated : retire 6 s = t := by
    change step ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩ s = _
    rw [step_sub_reg_imm .q .rsp 8 start.live]
    have pc := rip_advance start (next:=7) rfl
    have andFull (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    change s.rip + 4#64 = sitePC base 7 at pc
    simp [t,updateFlags, update, Flags.subResult, Cpu.getReg, Value.trunc, Value.writeView,
      Size.mask, andFull, pc, Regs.get]
  have obs : observe (instructionAt 6) s = plain base 10 4 := by
    change Access.mk s.rip 4 none none = _
    rw [start.rip]
    rfl
  have effect : Effect s (retire 6 s) (sitePC base 7) t.regs (plain base 10 4) := by
    rw [evaluated]
    exact ⟨rfl,rfl,updateFlags_frame _ _ _ _ _ rfl rfl,rfl⟩
  have result := goto start t.regs _ effect obs start.loaded
  rw [evaluated] at result
  exact result

theorem prologue {s : Cpu} (entry : Entry s) :
    ∃ t, Retires s.rip s (spillTrace s) t ∧ Cursor s.rip 7 t ∧
      t.regs = s.regs.set .rsp (s.regs.rsp - 56#64) ∧
      (∀ i < 6, t.mem.readN (wordAddress s i) 8 = s.regs.get saves[i]!) ∧
      t.mem.readN s.regs.rsp 8 = continuation s ∧
      (∀ addr, ¬(stackExtent s).Contains addr → t.mem.read addr = s.mem.read addr) := by
  obtain ⟨u,ru,cu,regs,words,returnAddr,others⟩ := save_prefix entry 6 (by decide)
  obtain ⟨rt,ct⟩ := reserve_local cu
  refine ⟨_,ru.trans rt,ct,?_,words,returnAddr,others⟩
  change u.regs.set .rsp (u.regs.rsp - 8#64) = _
  rw [regs,advance_rsp]
  change s.regs.set .rsp (s.regs.rsp - 48#64 - 8#64) = _
  rw [BitVec.sub_sub]
  rfl

def restores (s : Cpu) : List Access :=
  [plain s.rip 314 4, reading s.rip 318 2 (wordAddress s 5) 8,
    reading s.rip 320 2 (wordAddress s 4) 8, reading s.rip 322 2 (wordAddress s 3) 8,
    reading s.rip 324 2 (wordAddress s 2) 8, reading s.rip 326 1 (wordAddress s 1) 8,
    reading s.rip 327 1 (wordAddress s 0) 8, reading s.rip 328 1 s.regs.rsp 8]

private theorem release_local {base : Address} {s : Cpu} (start : Cursor base 89 s) :
    let t := updateFlags s .rsp (s.regs.rsp + 8#64) (Flags.add .q s.regs.rsp 8#64 s.flags) (sitePC base 90)
    Retires base s [plain base 314 4] t ∧ Cursor base 90 t := by
  let t := updateFlags s .rsp (s.regs.rsp + 8#64) (Flags.add .q s.regs.rsp 8#64 s.flags) (sitePC base 90)
  have evaluated : retire 89 s = t := by
    change step ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩ s = _
    have pc := rip_advance start (next:=90) rfl
    change s.rip + 4#64 = sitePC base 90 at pc
    have andFull (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [step, Cpu.stopped, start.live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Value.trunc, Value.writeView, Size.mask, Flags.addResult,
      andFull, t, updateFlags, update, pc]
  have obs : observe (instructionAt 89) s = plain base 314 4 := by
    change Access.mk s.rip 4 none none = _
    rw [start.rip]
    rfl
  have effect : Effect s (retire 89 s) (sitePC base 90) t.regs (plain base 314 4) := by
    rw [evaluated]
    exact ⟨rfl,rfl,updateFlags_frame _ _ _ _ _ rfl rfl,rfl⟩
  have result := goto start t.regs _ effect obs start.loaded
  rw [evaluated] at result
  exact result

private theorem pop_saved {s u : Cpu} (i : Nat) (small : i < 6)
    (start : Cursor s.rip ⟨90+i,by omega⟩ u)
    (sp : u.regs.rsp = wordAddress s (5-i))
    (word : u.mem.readN (wordAddress s (5-i)) 8 = s.regs.get saves[5-i]!) :
    let reg := saves[5-i]!
    let next : Fin 119 := ⟨91+i,by omega⟩
    let t := update (update u .rsp (wordAddress s (5-i) + 8#64) (sitePC s.rip next)) reg
      (s.regs.get reg) (sitePC s.rip next)
    Retires s.rip u [reading s.rip offsets[90+i]! instructions[90+i]!.len (wordAddress s (5-i)) 8] t ∧
      Cursor s.rip next t := by
  let current : Fin 119 := ⟨90+i,by omega⟩
  let next : Fin 119 := ⟨91+i,by omega⟩
  have decoded : instructionAt current = ⟨.pop .q (.reg saves[5-i]!),instructions[90+i]!.len⟩ := by
    have c : ∀ j : Fin 6, instructions[90+j.val]! =
        ⟨.pop .q (.reg saves[5-j.val]!),instructions[90+j.val]!.len⟩ := by decide +kernel
    exact c ⟨i,small⟩
  have writable : allowed saves[5-i]! = true := by
    have c : ∀ j : Fin 6, allowed saves[j.val]! = true := by decide +kernel
    exact c ⟨5-i,by omega⟩
  have different := Ne.symm (nonSP (5-i) (by omega))
  have fall : u.rip + BitVec.ofNat 64 instructions[90+i]!.len = sitePC s.rip next := by
    apply rip_advance start
    have c : ∀ j : Fin 6, offsets[90+j.val]! + instructions[90+j.val]!.len = offsets[91+j.val]! := by
      decide +kernel
    exact c ⟨i,small⟩
  have old := pop_step start saves[5-i]! writable different instructions[90+i]!.len decoded fall
  dsimp only at old ⊢
  rw [sp,word] at old
  exact old

private theorem beforePop (s : Cpu) (i : Nat) (small : i < 6) :
    s.regs.rsp - BitVec.ofNat 64 (8*(6-i)) = wordAddress s (5-i) := by
  unfold wordAddress
  rw [show 6-i = 5-i+1 by omega]

private theorem afterPop (s : Cpu) (i : Nat) (small : i < 6) :
    wordAddress s (5-i) + 8#64 = s.regs.rsp - BitVec.ofNat 64 (8*(6-(i+1))) := by
  rw [← beforePop s i small]
  rw [show 8*(6-i)=8*(6-(i+1))+8 by omega, BitVec.ofNat_add,← BitVec.sub_sub,BitVec.sub_add_cancel]

def poppedRegs (initial later : Regs) : Nat → Regs
  | 0 => later
  | n + 1 => (poppedRegs initial later n).set saves[5-n]! (initial.get saves[5-n]!)

theorem restored_registers (initial later : Regs) :
    poppedRegs initial later 6 = { later with rbx := initial.rbx, rbp := initial.rbp, r12 := initial.r12, r13 := initial.r13, r14 := initial.r14, r15 := initial.r15 } := by
  simp [poppedRegs,saves,Regs.set,Regs.get]

private theorem regs_set_comm (g : Regs) (r q : GPR) (v w : Address) (h : r ≠ q) :
    (g.set q w).set r v = (g.set r v).set q w := by
  cases r <;> cases q <;> first | rfl | exact False.elim (h rfl)

theorem pop_prefix {s u : Cpu} (start : Cursor s.rip 90 u)
    (sp : u.regs.rsp = s.regs.rsp - 48#64)
    (saved : ∀ i < 6, u.mem.readN (wordAddress s i) 8 = s.regs.get saves[i]!)
    (n : Nat) (bound : n ≤ 6) :
    ∃ t, Retires s.rip u ((List.range n).map fun i =>
      reading s.rip offsets[90+i]! instructions[90+i]!.len (wordAddress s (5-i)) 8) t ∧
      Cursor s.rip ⟨90+n,by omega⟩ t ∧ t.mem = u.mem ∧
      t.regs = (poppedRegs s.regs u.regs n).set .rsp (s.regs.rsp - BitVec.ofNat 64 (8*(6-n))) := by
  induction n with
  | zero =>
    refine ⟨u,.done _,start,rfl,?_⟩
    change u.regs = u.regs.set .rsp (s.regs.rsp - 48#64)
    rw [← sp]
    rfl
  | succ n ih =>
    obtain ⟨a,ra,ca,am,ar⟩ := ih (by omega)
    have asp : a.regs.rsp = wordAddress s (5-n) := by rw [ar]; exact beforePop s n (by omega)
    let addr := wordAddress s (5-n)
    let reg := saves[5-n]!
    let next : Fin 119 := ⟨91+n,by omega⟩
    let b := update (update a .rsp (addr+8#64) (sitePC s.rip next)) reg
      (s.regs.get reg) (sitePC s.rip next)
    have value : a.mem.readN addr 8 = s.regs.get reg := am.symm ▸ saved (5-n) (by omega)
    obtain ⟨rb,cb⟩ := pop_saved n (by omega) ca asp value
    have indexEq : next = ⟨90+(n+1),by omega⟩ := by
      apply Fin.ext
      dsimp [next]
      omega
    refine ⟨b,?_,indexEq ▸ cb,am,?_⟩
    · rw [List.range_succ,List.map_append]
      exact ra.trans rb
    · change (a.regs.set .rsp (addr+8#64)).set reg (s.regs.get reg) = _
      rw [ar,advance_rsp,afterPop s n (by omega)]
      rw [show poppedRegs s.regs u.regs (n+1) =
        (poppedRegs s.regs u.regs n).set reg (s.regs.get reg) from rfl]
      exact regs_set_comm _ _ _ _ _ (nonSP (5-n) (by omega))

theorem epilogue {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 89 u)
    (sp : u.regs.rsp = s.regs.rsp - 56#64)
    (saved : ∀ i < 6, u.mem.readN (wordAddress s i) 8 = s.regs.get saves[i]!)
    (ret : u.mem.readN s.regs.rsp 8 = continuation s) :
    ∃ t, Retires s.rip u (restores s) t ∧ t.rip = continuation s ∧ t.mem = u.mem ∧
      t.regs = { u.regs with rbx := s.regs.rbx, rbp := s.regs.rbp, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15, rsp := s.regs.rsp + 8#64 } := by
  let a := updateFlags u .rsp (u.regs.rsp+8#64) (Flags.add .q u.regs.rsp 8#64 u.flags) (sitePC s.rip 90)
  obtain ⟨ra,ca⟩ := release_local start
  have released : a.regs.rsp = s.regs.rsp - 48#64 := by
    change u.regs.rsp + 8#64 = _
    rw [sp,show (56#64) = 48#64 + 8#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]
  obtain ⟨b,rb,cb,bm,br⟩ := pop_prefix ca released saved 6 (by decide)
  have stackRestored : b.regs.rsp = s.regs.rsp := by rw [br]; simp [Regs.set]
  have continuationRestored : continuation b = continuation s := by
    unfold continuation
    rw [stackRestored,bm]
    exact ret
  let t := update b .rsp (b.regs.rsp+8#64) (continuation b)
  have rs := ret_step cb (by rw [continuationRestored]; exact entry.returnCanonical)
  refine ⟨t,?_,continuationRestored,bm,?_⟩
  · have rc : Retires s.rip b [reading s.rip 328 1 s.regs.rsp 8] t := by
      change Retires s.rip b [reading s.rip 328 1 s.regs.rsp 8]
        (update b .rsp (b.regs.rsp+8#64) (continuation b))
      have sameEvent : [reading s.rip 328 1 b.regs.rsp 8] = [reading s.rip 328 1 s.regs.rsp 8] := by
        rw [stackRestored]
      rw [← sameEvent]
      exact rs
    exact ra.trans (rb.trans rc)
  · change b.regs.set .rsp (b.regs.rsp + 8#64) = _
    rw [stackRestored,br,advance_rsp,restored_registers]
    rfl

end Discv5.ENRTextDecode.X86_64
