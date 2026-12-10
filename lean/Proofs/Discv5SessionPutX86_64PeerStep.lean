import Proofs.Discv5SessionPutX86_64FetchBounds
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem peer_readN_eq {m m' : Mem} (p : Val) (n : Nat)
    (same : ∀ i, i < n → m.read (p + BitVec.ofNat 64 i) = m'.read (p + BitVec.ofNat 64 i)) :
    m.readN p n = m'.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have front : m.read p = m'.read p := by simpa using same 0 (by omega)
    have rest (i : Nat) (inside : i < n) :
        m.read (p + 1#64 + BitVec.ofNat 64 i) = m'.read (p + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)
    simp only [Mem.readN, front]
    exact congrArg (fun v : Val => (v <<< 8) ||| (m'.read p).setWidth 64) (ih _ rest)

def SameRead (s : Cpu) (m : Mem) (i : Instr) : Prop :=
  ∀ p n, (observe s i).read = some (p, n) →
    ∀ k, k < n → m.read (p + BitVec.ofNat 64 k) = s.mem.read (p + BitVec.ofNat 64 k)

private theorem immediateRead {s : Cpu} {m : Mem} {i : Instr} (h : SameRead s m i)
    {p : Val} {n : Nat} (read : (observe s i).read = some (p, n)) :
    m.readN p n = s.mem.readN p n :=
  peer_readN_eq p n (h p n read)


theorem ReadOnly.replaceMemory {i : Instr} {s : Cpu} {m : Mem}
    (ordinary : ReadOnly i) (reads : SameRead s m i) :
    step i {s with mem := m} = {step i s with mem := m} := by
  cases ordinary
  case word r ea n =>
    have value : m.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) =
        s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) :=
      immediateRead reads rfl
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.halt, wellFormed2, Operand.isMem,
      Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
    simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
    rw [value]
    repeat' first | rfl | split
  case octet r ea n =>
    have value : m.readSize .b (ea.addr s (s.rip + BitVec.ofNat 64 n)) =
        s.mem.readSize .b (ea.addr s (s.rip + BitVec.ofNat 64 n)) :=
      immediateRead reads rfl
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.halt, wellFormed2, Operand.isMem,
      Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
    simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
    rw [value]
    repeat' first | rfl | split
  case compare ea v n =>
    have value : m.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) =
        s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) :=
      immediateRead reads rfl
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.halt, Cpu.readMem,
      wellFormed2, Operand.isMem, Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
    simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
    rw [value]
    repeat' first | rfl | split
  case ret n =>
    have value : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := immediateRead reads rfl
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.readMem,
      Cpu.setReg, Cpu.halt, Regs.get, Bool.false_and]
    rw [value]
    repeat' first | rfl | split
  all_goals
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip,
      Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.halt, wellFormed2,
      Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or, Ea.addr, Ea.offset, Cpu.segBase]
    repeat' first | rfl | split


theorem NoWrite.replaceMemory {i : Instr} {s : Cpu} {m : Mem}
    (ordinary : NoWrite i) (reads : SameRead s m i) :
    step i {s with mem := m} = {step i s with mem := m} := by
  cases ordinary with
  | plain plain => exact plain.replaceMemory reads
  | unary op sz reg n =>
    cases op <;> cases sz
    all_goals simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg,
      Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, wellFormed2,
      Operand.isMem, Operand.locked, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Bool.false_and, Bool.false_or, Bool.not_false]
    all_goals repeat' first | rfl | split
  | conditionalMove cc sz dst src n =>
    cases sz
    all_goals simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg,
      Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem, Operand.locked,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Bool.false_and, Bool.false_or, Bool.not_false]
    all_goals repeat' first | rfl | split
  | compareWord dst ea n =>
    have value : m.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) =
        s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) := immediateRead reads rfl
    simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, wellFormed2, Operand.isMem, Operand.locked,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
    simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
    rw [value]
    repeat' first | rfl | split
  | xorOctet dst ea n =>
    have value : m.readSize .b (ea.addr s (s.rip + BitVec.ofNat 64 n)) =
        s.mem.readSize .b (ea.addr s (s.rip + BitVec.ofNat 64 n)) := immediateRead reads rfl
    simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, wellFormed2, Operand.isMem, Operand.locked,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
    simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
    rw [value]
    repeat' first | rfl | split
  | setCondition cc dst n =>
    simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.writeOperand,
      Operand.locked, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Bool.false_and, Bool.false_or, Bool.not_false]
    repeat' first | rfl | split
  | pop dst n =>
    have value : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := immediateRead reads rfl
    simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.popValue, Cpu.readMem,
      Cpu.writeOperand, Regs.get, Operand.locked, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Bool.false_and, Bool.false_or, Bool.not_false]
    rw [value]
    repeat' first | rfl | split


def PeerReadEq (m n : Mem) : Prop := ∀ a, m.read a = n.read a

theorem peer_readEq_patch {m m' : Mem} (same : PeerReadEq m m') (a : Val) (b : BitVec 8) :
    PeerReadEq (m.write a b) (m'.write a b) := by
  intro p
  by_cases eq : p = a
  · subst p
    simp
  · simpa only [Mem.read_write_ne _ _ _ _ eq] using same p

theorem peer_write_commute (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    PeerReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases left : q = a
  · subst q
    simp [apart]
  · by_cases right : q = p
    · subst q
      simp [apart.symm]
    · simp [left, right]

theorem peer_writeN_commute {m m' : Mem} {a : Val} {b : BitVec 8}
    (same : PeerReadEq m' (m.write a b)) (p v : Val) (n : Nat)
    (away : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    PeerReadEq (m'.writeN p v n) ((m.writeN p v n).write a b) := by
  induction n generalizing m m' p v with
  | zero => exact same
  | succ n ih =>
    have head : a ≠ p := by simpa using away 0 (by omega)
    have tail (i : Nat) (inside : i < n) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact away (1+i) (by omega)
    let w := v.setWidth 8
    have edge : PeerReadEq (m'.write p w) ((m.write p w).write a b) :=
      fun q => (peer_readEq_patch same p w q).trans (peer_write_commute m a p b w head q)
    exact ih edge _ _ tail



def RelatedPatch (s t : Cpu) (a : Address) (v : BitVec 8) : Prop :=
  t = {s with mem := t.mem} ∧ PeerReadEq t.mem (s.mem.write a v)

theorem step_peer {s t : Cpu} {a : Address} {v : BitVec 8} {i : Instr}
    (related : RelatedPatch s t a v) (shape : MemoryForm i) (live : s.ms = none)
    (clear : s.flags.df = false)
    (noRead : ∀ p n, (observe s i).read = some (p, n) → ∀ j < n, p + BitVec.ofNat 64 j ≠ a)
    (noWrite : ∀ p n, (observe s i).write = some (p, n) → ∀ j < n, a ≠ p + BitVec.ofNat 64 j) :
    RelatedPatch (step i s) (step i t) a v := by
  let m := t.mem
  have same : PeerReadEq m (s.mem.write a v) := related.2
  have eq : t = {s with mem := m} := related.1
  have running : ({s with mem := m} : Cpu).ms = none := live
  rw [eq]
  cases shape with
  | noWrite plain =>
    have reads : SameRead s m i := by
      intro p n trace j inside
      rw [same, Mem.read_write_ne _ _ _ _ (noRead p n trace j inside)]
    rw [plain.replaceMemory reads]
    exact ⟨rfl, by rw [plain.memEffect]; exact same⟩
  | push reg len =>
    rw [Discv5.Bucket.X86_64.push_effect s reg len live,
      Discv5.Bucket.X86_64.push_effect _ reg len running]
    exact ⟨rfl, peer_writeN_commute same _ _ _ (noWrite _ _ rfl)⟩
  | call delta len =>
    by_cases can : canonical (s.rip + BitVec.ofNat 64 len + delta) = true
    · rw [step_call_rel delta live can, step_call_rel delta running can]
      exact ⟨rfl, peer_writeN_commute same _ _ _ (noWrite _ _ rfl)⟩
    · simp [step, Cpu.stopped, live, can, Cpu.halt, RelatedPatch, same]
  | store ea src len unlocked =>
    rw [step_mov_mem_reg .q ea src live unlocked, step_mov_mem_reg .q ea src running unlocked]
    exact ⟨rfl, peer_writeN_commute same _ _ _ (noWrite _ _ rfl)⟩
  | storeImm ea value len unlocked =>
    rw [store_imm_step s len ea value live unlocked, store_imm_step _ len ea value running unlocked]
    exact ⟨rfl, peer_writeN_commute same _ _ _ (noWrite _ _ rfl)⟩
  | copy =>
    by_cases zero : s.regs.rcx = 0
    · rw [Discv5.Copy.X86_64.iterationExit _ live zero,
        Discv5.Copy.X86_64.iterationExit _ running zero]
      exact ⟨rfl, same⟩
    · have ne : s.regs.rcx ≠ 0#64 := zero
      have read : (observe s Discv5.Copy.X86_64.copyBytes).read = some (s.regs.rsi, 1) := by
        simp [observe, Discv5.Copy.X86_64.copyBytes, ne]
      have write : (observe s Discv5.Copy.X86_64.copyBytes).write = some (s.regs.rdi, 1) := by
        simp [observe, Discv5.Copy.X86_64.copyBytes, ne]
      have readApart : s.regs.rsi ≠ a := by simpa using noRead _ _ read 0 (by omega)
      have writeApart : a ≠ s.regs.rdi := by simpa using noWrite _ _ write 0 (by omega)
      have sameByte : m.read s.regs.rsi = s.mem.read s.regs.rsi := by
        rw [same, Mem.read_write_ne _ _ _ _ readApart]
      rw [Discv5.Copy.X86_64.iteration _ live clear zero,
        Discv5.Copy.X86_64.iteration _ running clear zero]
      refine ⟨rfl, ?_⟩
      change PeerReadEq (m.write s.regs.rdi (m.read s.regs.rsi))
        ((s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)).write a v)
      rw [sameByte]
      intro q
      exact (peer_readEq_patch same _ _ q).trans (peer_write_commute _ _ _ _ _ writeApart q)


theorem observe_replaced_memory (s : Cpu) (m : Mem) (i : Instr) (classified : Classified i) :
    observe {s with mem := m} i = observe s i := by
  rcases classified with own | find | equal | copy
  · simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (by_cases zero : s.regs.rcx = 0#64 <;> simp [Discv5.Copy.X86_64.copyBytes, observe, zero])
  · simp only [Discv5.SessionFind.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at find
    rcases find with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (by_cases zero : s.regs.rcx = 0#64 <;> simp [Discv5.Copy.X86_64.copyBytes, observe, zero])
  · simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at equal
    rcases equal with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (by_cases zero : s.regs.rcx = 0#64 <;> simp [Discv5.Copy.X86_64.copyBytes, observe, zero])
  · simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at copy
    rcases copy with rfl | rfl | rfl | rfl
    all_goals first | rfl | (by_cases zero : s.regs.rcx = 0#64 <;> simp [Discv5.Copy.X86_64.copyBytes, observe, zero])


theorem fetch_with_images {base : Address} {s : Cpu} {m : Mem} {i : Instr}
    (original : Images base s) (patched : Images base {s with mem := m})
    (fetched : fetch base s = some i) : fetch base {s with mem := m} = some i := by
  unfold fetch at fetched ⊢
  dsimp only at fetched ⊢
  by_cases own : (s.rip - base).toNat < Image.x86_64.length
  · simp only [own, if_true] at fetched ⊢
    by_cases member : (s.rip - base).toNat ∈ offsets
    · simp only [member, if_true] at fetched ⊢
      rw [original.1] at fetched; rw [patched.1]; exact fetched
    · simp only [member, if_false] at fetched; contradiction
  · simp only [own, if_false] at fetched ⊢
    by_cases copy : (s.rip - copyTarget base).toNat < Discv5.Copy.Image.x86_64.length
    · simp only [copy, if_true] at fetched ⊢
      unfold Discv5.Copy.X86_64.fetch at fetched ⊢
      dsimp only at fetched ⊢
      by_cases member : (s.rip - copyTarget base).toNat ∈ Discv5.Copy.X86_64.offsets
      · simp only [member, if_true] at fetched ⊢
        rw [original.2.2.2] at fetched; rw [patched.2.2.2]; exact fetched
      · simp only [member, if_false] at fetched; contradiction
    · simp only [copy, if_false] at fetched ⊢
      unfold Discv5.SessionFind.X86_64.fetch at fetched ⊢
      dsimp only at fetched ⊢
      by_cases find : (s.rip - findTarget base).toNat < Discv5.SessionFind.Image.x86_64.length
      · simp only [find, if_true] at fetched ⊢
        by_cases member : (s.rip - findTarget base).toNat ∈ Discv5.SessionFind.X86_64.offsets
        · simp only [member, if_true] at fetched ⊢
          rw [original.2.1] at fetched; rw [patched.2.1]; exact fetched
        · simp only [member, if_false] at fetched; contradiction
      · simp only [find, if_false] at fetched ⊢
        obtain ⟨site, here⟩ := equal_fetch_site fetched
        have originalStep := Discv5.Model.ByteEqual.X86_64.fetch_instruction original.2.2.1 site here
        have same : i = Discv5.Model.ByteEqual.X86_64.instructions[site.val]! := Option.some.inj (fetched.symm.trans originalStep)
        subst i
        exact Discv5.Model.ByteEqual.X86_64.fetch_instruction patched.2.2.1 site here


theorem Replay.peer {base stop : Address} {s final patched : Cpu} {events : List Access}
    (run : Replay base stop s events final) (images : Images base s) (clear : s.flags.df = false)
    (safe : ∀ e ∈ events, CodeWriteSafe base e) (a : Address) (v : BitVec 8)
    (outsideImage : ¬ImageByte base a)
    (reads : ∀ e ∈ events, ∀ p n, e.read = some (p, n) → ∀ j < n, p + BitVec.ofNat 64 j ≠ a)
    (writes : ∀ e ∈ events, ∀ p n, e.write = some (p, n) → ∀ j < n, a ≠ p + BitVec.ofNat 64 j)
    (related : RelatedPatch s patched a v) :
    ∃ output, Replay base stop patched events output ∧ RelatedPatch final output a v := by
  induction run generalizing patched with
  | done => exact ⟨patched, .done _, related⟩
  | @next u final i tail live away fetched rest ih =>
    have classified := fetched_classified images.1 images.2.1 images.2.2.1 fetched
    have same := classified_step_ambient u i live clear classified
    have nextClear : (step i u).flags.df = false :=
      (congrArg (fun x => x.2.2.2.2.2.1) same).trans clear
    have patchedImages : Images base patched := by
      apply images_transfer base u patched images
      intro q inImage
      rw [related.2, Mem.read_write_ne]
      intro equal
      exact outsideImage (equal ▸ inImage)
    have patchedFetch : fetch base patched = some i := by
      rw [related.1]
      exact fetch_with_images images patchedImages fetched
    have patchedLive : patched.ms = none := by rw [related.1]; exact live
    have patchedAway : patched.rip ≠ stop := by rw [related.1]; exact away
    have nextRelated := step_peer related (classified_memory_form classified) live clear
      (reads _ (List.mem_cons_self ..)) (writes _ (List.mem_cons_self ..))
    have nextImages : Images base (step i u) := by
      apply images_transfer base u (step i u) images
      intro q inImage
      apply memory_step_frame (classified_memory_form classified) live clear
      intro p n write j hj equal
      exact (safe _ (List.mem_cons_self ..) p n write j hj) (equal ▸ inImage)
    obtain ⟨output, continuation, finalRelated⟩ := ih nextImages nextClear
      (fun e member => safe e (List.mem_cons_of_mem _ member))
      (fun e member => reads e (List.mem_cons_of_mem _ member))
      (fun e member => writes e (List.mem_cons_of_mem _ member)) nextRelated
    refine ⟨output, ?_, finalRelated⟩
    have sameObserve : observe patched i = observe u i := by
      rw [related.1]
      exact observe_replaced_memory u patched.mem i classified
    rw [← sameObserve]
    exact .next patchedLive patchedAway patchedFetch continuation


theorem Replay.images_after {base stop : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (images : Images base s) (clear : s.flags.df = false)
    (safe : ∀ e ∈ events, CodeWriteSafe base e) : Images base t := by
  induction run with
  | done => exact images
  | @next u v i tail live away fetched rest ih =>
    have classified := fetched_classified images.1 images.2.1 images.2.2.1 fetched
    have ambient := classified_step_ambient u i live clear classified
    have nextClear : (step i u).flags.df = false :=
      (congrArg (fun x => x.2.2.2.2.2.1) ambient).trans clear
    have nextImages : Images base (step i u) := by
      apply images_transfer base u (step i u) images
      intro q inImage
      apply memory_step_frame (classified_memory_form classified) live clear
      intro p n write j hj equal
      exact (safe _ (List.mem_cons_self ..) p n write j hj) (equal ▸ inImage)
    exact ih nextImages nextClear (fun e member => safe e (List.mem_cons_of_mem _ member))


theorem entry_peer_commutes {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s)
    (keys : KeySources s) (regions : FrameRegions s)
    (lower : 128 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64)
    (images : Images s.rip s) (separate : ImagesSeparate s) (clear : s.flags.df = false) :
    ∃ final events, Replay s.rip stop s events final ∧ final.rip = stop ∧
      ∀ mid before, Replay s.rip stop s before mid → ∀ a v,
        ¬ImageByte s.rip a →
        (∀ e ∈ events, ∀ q n, e.read = some (q, n) → ∀ j < n, q + BitVec.ofNat 64 j ≠ a) →
        ¬(Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains a →
        ¬(Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains a →
        ∃ suffix output, events = before ++ suffix ∧
          Replay s.rip stop {mid with mem := mid.mem.write a v} suffix output ∧ RelatedPatch final output a v := by
  obtain ⟨final, events, run, pc, effect, frame, abi, length, progress⟩ :=
    entry_bounded_progress p source clock keys regions lower upper images separate clear
  refine ⟨final, events, run, pc, ?_⟩
  intro mid before prefixRun a v outside readAway stackAway outputAway
  obtain ⟨prefixLength, ambient, prefixWrites, suffix, split, rest⟩ := progress mid before prefixRun
  have beforeSafe : ∀ e ∈ before, CodeWriteSafe s.rip e :=
    fun e member => bounded_write_safe s e separate (prefixWrites e member)
  have midImages := prefixRun.images_after images clear beforeSafe
  have midClear : mid.flags.df = false := by
    exact (congrArg (fun x => x.2.2.2.2.2.1) ambient).trans clear
  have allWrites := (progress final events run).2.2.1
  have suffixSafe : ∀ e ∈ suffix, CodeWriteSafe s.rip e := by
    intro e member
    apply bounded_write_safe s e separate
    apply allWrites
    rw [split]
    exact List.mem_append_right before member
  have suffixReads : ∀ e ∈ suffix, ∀ q n, e.read = some (q, n) → ∀ j < n, q + BitVec.ofNat 64 j ≠ a := by
    intro e member
    apply readAway e
    rw [split]
    exact List.mem_append_right before member
  have suffixWrites : ∀ e ∈ suffix, ∀ q n, e.write = some (q, n) → ∀ j < n, a ≠ q + BitVec.ofNat 64 j := by
    intro e member
    intro q n write j hj equal
    have bound := allWrites e (by rw [split]; exact List.mem_append_right before member) q n write j hj
    rcases bound with inStack | inOutput
    · exact stackAway (equal ▸ inStack)
    · exact outputAway (equal ▸ inOutput)
  have initial : RelatedPatch mid {mid with mem := mid.mem.write a v} a v := ⟨rfl, fun _ => rfl⟩
  obtain ⟨output, replay, patch⟩ := rest.peer midImages midClear suffixSafe a v outside suffixReads suffixWrites initial
  exact ⟨suffix, output, split, replay, patch⟩

end Discv5.SessionPut.X86_64
