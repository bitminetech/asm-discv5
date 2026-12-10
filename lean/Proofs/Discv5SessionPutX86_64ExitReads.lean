import Proofs.Discv5SessionPutX86_64ExitWriteTrace
import Proofs.Discv5SessionPutX86_64TailReads
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem return_prepare_wr {base stop : Address} {s : Cpu}
    (cursor : Cursor base (50 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop) :
    ∃ t events, Replay base stop s events t ∧ Cursor base (52 : Site) t ∧
      t = returnReady base s ∧ t.regs.rax = s.regs.r14 ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.mem = s.mem ∧ (∀ e ∈ events, e.write = none ∧ e.read = none) := by
  let a : Cpu := {s with regs := s.regs.set .rax s.regs.r14, rip := sitePC base (51 : Site)}
  let b := returnReady base s
  have first := move_at (j := 51) cursor (by rw [cursor.here]; exact away 50)
    .rax .r14 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s _ a ∧ Cursor base 51 a at first
  have effect : step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ a = b := by
    rw [Discv5.Bucket.X86_64.immediate_add a .rsp 8 4 first.2.live, first.2.here]
    simp [b, returnReady, a, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView_q, sitePC, offsets, BitVec.add_assoc]
    rfl
  have op : instructionAt (51 : Site) = ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ := by decide +kernel
  have fetched := fetch_site base a 51 first.2.loaded first.2.here
  rw [op] at fetched
  have last : Replay base stop a [observe a ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩] b := by
    rw [← effect]
    exact .next first.2.live (by rw [first.2.here]; exact away 51) fetched (.done _)
  refine ⟨b, _, first.1.append last, ?_, rfl, ?_⟩
  · exact ⟨rfl, by simpa [b, returnReady, a] using cursor.live,
      by simpa [b, returnReady, a] using cursor.loaded⟩
  · simp [b, returnReady, a, Regs.set, observe]

theorem restore_six_wr {base stop : Address} {s orig : Cpu}
    (readStack : ∀ k < 48, ReadRegion orig (s.regs.rsp + BitVec.ofNat 64 k))
    (cursor : Cursor base (52 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop) :
    ∃ t events, Replay base stop s events t ∧ Cursor base (58 : Site) t ∧
      t.regs.rax = s.regs.rax ∧ t.regs.rsp = s.regs.rsp + 48#64 ∧ t.mem = s.mem ∧
      t.regs.r15 = s.mem.readSize .q s.regs.rsp ∧
      t.regs.r14 = s.mem.readSize .q (s.regs.rsp + 8#64) ∧
      t.regs.r13 = s.mem.readSize .q (s.regs.rsp + 16#64) ∧
      t.regs.r12 = s.mem.readSize .q (s.regs.rsp + 24#64) ∧
      t.regs.rbp = s.mem.readSize .q (s.regs.rsp + 32#64) ∧
      t.regs.rbx = s.mem.readSize .q (s.regs.rsp + 40#64) ∧ (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
  let t1 := popState base 53 .r15 s
  have h1 := pop_at (j := 53) cursor (by rw [cursor.here]; exact away 52)
    .r15 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop s _ t1 ∧ Cursor base 53 t1 at h1
  let t2 := popState base 54 .r14 t1
  have h2 := pop_at (j := 54) h1.2 (by rw [h1.2.here]; exact away 53)
    .r14 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop t1 _ t2 ∧ Cursor base 54 t2 at h2
  let t3 := popState base 55 .r13 t2
  have h3 := pop_at (j := 55) h2.2 (by rw [h2.2.here]; exact away 54)
    .r13 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop t2 _ t3 ∧ Cursor base 55 t3 at h3
  let t4 := popState base 56 .r12 t3
  have h4 := pop_at (j := 56) h3.2 (by rw [h3.2.here]; exact away 55)
    .r12 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop t3 _ t4 ∧ Cursor base 56 t4 at h4
  let t5 := popState base 57 .rbp t4
  have h5 := pop_at (j := 57) h4.2 (by rw [h4.2.here]; exact away 56)
    .rbp 1 (by decide +kernel) (by decide +kernel)
  change Replay base stop t4 _ t5 ∧ Cursor base 57 t5 at h5
  let t6 := popState base 58 .rbx t5
  have h6 := pop_at (j := 58) h5.2 (by rw [h5.2.here]; exact away 57)
    .rbx 1 (by decide +kernel) (by decide +kernel)
  change Replay base stop t5 _ t6 ∧ Cursor base 58 t6 at h6
  refine ⟨t6, _, (((((h1.1.append h2.1).append h3.1).append h4.1).append h5.1).append h6.1), h6.2, ?_⟩
  simp [t6, t5, t4, t3, t2, t1, popState, Regs.set, BitVec.add_assoc]
  simp only [ReadBound]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p n h j hj; cases h; simpa using readStack j (by omega)
  · intro p n h j hj; cases h; simpa [BitVec.ofNat_add, BitVec.add_assoc] using readStack (8 + j) (by omega)
  · intro p n h j hj; cases h; simpa [BitVec.ofNat_add, BitVec.add_assoc] using readStack (16 + j) (by omega)
  · intro p n h j hj; cases h; simpa [BitVec.ofNat_add, BitVec.add_assoc] using readStack (24 + j) (by omega)
  · intro p n h j hj; cases h; simpa [BitVec.ofNat_add, BitVec.add_assoc] using readStack (32 + j) (by omega)
  · intro p n h j hj; cases h; simpa [BitVec.ofNat_add, BitVec.add_assoc] using readStack (40 + j) (by omega)


theorem return_at_wr {base stop : Address} {s orig : Cpu}
    (readStack : ∀ j < 8, ReadRegion orig (s.regs.rsp + BitVec.ofNat 64 j))
    (cursor : Cursor base (58 : Site) s) (away : s.rip ≠ stop)
    (canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t events, Replay base stop s events t ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = s.regs.rax ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs = s.regs.set .rsp (s.regs.rsp + 8#64) ∧ (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
  let t : Cpu := {s with
    regs := s.regs.set .rsp (s.regs.rsp + 8#64)
    rip := s.mem.readSize .q s.regs.rsp}
  have effect : step ⟨.ret, 1⟩ s = t := by
    have h := Discv5.Bucket.X86_64.return_effect s cursor.live canonicalReturn
    simpa [Discv5.Bucket.X86_64.continuation, Cpu.setReg, Cpu.setRip, Value.writeView_q, t] using h
  have op : instructionAt (58 : Site) = ⟨.ret, 1⟩ := by decide +kernel
  have fetched := fetch_site base s 58 cursor.loaded cursor.here
  rw [op] at fetched
  have run : Replay base stop s [observe s ⟨.ret, 1⟩] t := by
    rw [← effect]
    exact .next cursor.live away fetched (.done _)
  refine ⟨t, _, run, ?_⟩
  simpa [t, Regs.set, cursor.live, observe, ReadBound] using readStack


theorem exit_run_wr {base stop : Address} {s orig : Cpu}
    (readStack : ∀ k < 64, ReadRegion orig (s.regs.rsp + BitVec.ofNat 64 k))
    (cursor : Cursor base (50 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (canonicalReturn : canonical (s.mem.readSize .q (s.regs.rsp + 56#64)) = true) :
    ∃ t events, Replay base stop s events t ∧
      t.rip = s.mem.readSize .q (s.regs.rsp + 56#64) ∧
      t.regs.rsp = s.regs.rsp + 64#64 ∧ t.regs.rax = s.regs.r14 ∧ t.mem = s.mem ∧
      t.regs.r15 = s.mem.readSize .q (s.regs.rsp + 8#64) ∧
      t.regs.r14 = s.mem.readSize .q (s.regs.rsp + 16#64) ∧
      t.regs.r13 = s.mem.readSize .q (s.regs.rsp + 24#64) ∧
      t.regs.r12 = s.mem.readSize .q (s.regs.rsp + 32#64) ∧
      t.regs.rbp = s.mem.readSize .q (s.regs.rsp + 40#64) ∧
      t.regs.rbx = s.mem.readSize .q (s.regs.rsp + 48#64) ∧ t.ms = none ∧ (∀ e ∈ events, e.write = none) ∧ (∀ e ∈ events, ReadBound orig e) := by
  obtain ⟨a, ea, ra, ca, _, ar, asp, am, wa⟩ := return_prepare_wr cursor away
  obtain ⟨b, eb, rb, cb, br, bsp, bm, b15, b14, b13, b12, bp, bb, wb, rbRead⟩ := restore_six_wr (by intro k hk; simpa [asp, BitVec.ofNat_add, BitVec.add_assoc] using readStack (8 + k) (by omega)) ca away
  have retValue : b.mem.readSize .q b.regs.rsp = s.mem.readSize .q (s.regs.rsp + 56#64) := by
    simp [bm, am, bsp, asp, BitVec.add_assoc]
  obtain ⟨t, et, rt, pc, sp, rax, mem, live, regs, wt, rtRead⟩ :=
    return_at_wr (by intro j hj; simpa [bsp, asp, BitVec.ofNat_add, BitVec.add_assoc] using readStack (56 + j) (by omega)) cb (by rw [cb.here]; exact away 58) (by simpa [retValue] using canonicalReturn)
  have writes : ∀ e ∈ (ea ++ eb) ++ et, e.write = none := by
    intro e member
    simp only [List.mem_append] at member
    rcases member with (a | b) | c
    · exact (wa e a).1
    · exact wb e b
    · exact wt e c
  have reads : ∀ e ∈ (ea ++ eb) ++ et, ReadBound orig e := by
    intro e member
    simp only [List.mem_append] at member
    rcases member with (a | b) | c
    · intro p n read j hj
      rw [(wa e a).2] at read
      cases read
    · exact rbRead e b
    · exact rtRead e c
  refine ⟨t, (ea ++ eb) ++ et, (ra.append rb).append rt, ?_⟩
  rw [regs] at rax
  simp [pc, retValue, sp, bsp, asp, rax, br, ar, mem, bm, am, regs, Regs.set,
    b15, b14, b13, b12, bp, bb, BitVec.add_assoc, live, writes, reads]
  constructor
  · intro e member
    exact writes e (by simpa using member)
  · intro e member
    exact reads e (by simpa using member)



theorem tail_exit_wr {base stop : Address} {s : Cpu}
    {orig : Cpu} (valid : (Discv5.SessionPut.ExpectedX86_64.outputSlot orig).Valid)
    (chosen : s.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress orig)
    (readKeys : ∀ src ∈ [s.regs.r12, s.regs.r13], ∀ off ∈ [0#64, 8#64], ∀ j < 8,
      ReadRegion orig (src + off + BitVec.ofNat 64 j))
    (readClock : ∀ j < 8, ReadRegion orig (s.regs.r15 + 24#64 + BitVec.ofNat 64 j))
    (readStack : ∀ k < 64, ReadRegion orig (s.regs.rsp + BitVec.ofNat 64 k))
    (cursor : Cursor base (37 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (codeApart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m)
    (stackApart : ∀ k < 64, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 k ≠ s.regs.r14 + off + BitVec.ofNat 64 j)
    (canonicalReturn : canonical (s.mem.readSize .q (s.regs.rsp + 56#64)) = true) :
    ∃ t events, Replay base stop s events t ∧
      t.rip = s.mem.readSize .q (s.regs.rsp + 56#64) ∧
      t.regs.rsp = s.regs.rsp + 64#64 ∧ t.regs.rax = s.regs.r14 ∧
      t.regs.r15 = s.mem.readSize .q (s.regs.rsp + 8#64) ∧
      t.regs.r14 = s.mem.readSize .q (s.regs.rsp + 16#64) ∧
      t.regs.r13 = s.mem.readSize .q (s.regs.rsp + 24#64) ∧
      t.regs.r12 = s.mem.readSize .q (s.regs.rsp + 32#64) ∧
      t.regs.rbp = s.mem.readSize .q (s.regs.rsp + 40#64) ∧
      t.regs.rbx = s.mem.readSize .q (s.regs.rsp + 48#64) ∧ t.ms = none ∧
      (∀ q, (∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
        q ≠ s.regs.r14 + off + BitVec.ofNat 64 j) → t.mem.read q = s.mem.read q) ∧
      (∀ e ∈ events, WriteBound orig e) ∧ (∀ e ∈ events, ReadBound orig e) := by
  obtain ⟨a, b, c, d, z, w, ew, run, cw, ma, mb, mc, md, mz, mw, r14, kept, bound, tailReads⟩ :=
    write_tail_wr valid chosen readKeys readClock cursor away codeApart
  have frame : ∀ q, (∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      q ≠ s.regs.r14 + off + BitVec.ofNat 64 j) → w.mem.read q = s.mem.read q :=
    fun q apart => tail_frame ma mb mc md mz mw q apart
  have word (k : Nat) (bound : k + 8 ≤ 64) :
      w.mem.readSize .q (s.regs.rsp + BitVec.ofNat 64 k) =
        s.mem.readSize .q (s.regs.rsp + BitVec.ofNat 64 k) := by
    unfold Mem.readSize
    apply Discv5.IPLAN.X86_64.readN_eq
    intro i hi
    apply frame
    intro off ho j hj
    have hi' : i < 8 := by simpa using hi
    have a := stackApart (k + i) (by omega) off ho j hj
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using a
  have sp : w.regs.rsp = s.regs.rsp := kept.2.2.2.2.2
  have retCan : canonical (w.mem.readSize .q (w.regs.rsp + 56#64)) = true := by
    rw [sp, word 56 (by omega)]
    exact canonicalReturn
  obtain ⟨t, et, exit, pc, tsp, value, mem, t15, t14, t13, t12, tbp, tbx, live, noWrites, exitReads⟩ :=
    exit_run_wr (by simpa [sp] using readStack) cw away retCan
  refine ⟨t, ew ++ et, run.append exit, ?_⟩
  have frame' : ∀ q, (∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      q ≠ s.regs.r14 + off + BitVec.ofNat 64 j) → t.mem.read q = s.mem.read q := by
    intro q apart
    rw [mem]
    exact frame q apart
  refine ⟨?_, ?_, value.trans r14, ?_, ?_, ?_, ?_, ?_, ?_, live, frame', ?_⟩
  · simpa [sp, word 56 (by omega)] using pc
  · simpa [sp] using tsp
  · simpa [sp, word 8 (by omega)] using t15
  · simpa [sp, word 16 (by omega)] using t14
  · simpa [sp, word 24 (by omega)] using t13
  · simpa [sp, word 32 (by omega)] using t12
  · simpa [sp, word 40 (by omega)] using tbp
  · simpa [sp, word 48 (by omega)] using tbx

  · constructor
    · intro e member
      rcases List.mem_append.mp member with before | after
      · exact bound e before
      · intro p n write
        rw [noWrites e after] at write
        cases write
    · intro e member
      rcases List.mem_append.mp member with before | after
      · exact tailReads e before
      · exact exitReads e after



theorem entry_to_return_wr {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : TerminationPolicy authority g1 g2 stop s) (lower : 128 ≤ s.regs.rsp.toNat)
    (upper : s.regs.rsp.toNat + 8 ≤ 2^64)
    (writeValid : (writeKeyLoan s).Valid) (readValid : (readKeyLoan s).Valid)
    (clockValid : (clockLoan s).Valid) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧
      t.regs.rsp = tailSP s + 64#64 ∧
      t.regs.rax = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      t.regs.r15 = (findInput s).mem.readSize .q (tailSP s + 8#64) ∧
      t.regs.r14 = (findInput s).mem.readSize .q (tailSP s + 16#64) ∧
      t.regs.r13 = (findInput s).mem.readSize .q (tailSP s + 24#64) ∧
      t.regs.r12 = (findInput s).mem.readSize .q (tailSP s + 32#64) ∧
      t.regs.rbp = (findInput s).mem.readSize .q (tailSP s + 40#64) ∧
      t.regs.rbx = (findInput s).mem.readSize .q (tailSP s + 48#64) ∧ t.ms = none ∧
      (∀ e ∈ events, WriteBound s e) ∧ (∀ e ∈ events, ReadBound s e) := by
  obtain ⟨u, v, a, w, before, child, firstTrace, secondTrace, start, findDone, findFrame, findMemory, done1, done2,
    cw, selected, sp, r12, r13, r15, v14, a14, vbx, vbp, abp, vsp, asp, copied1, copied2, frame1, frame2, frame, bound, startReads⟩ :=
      selection_to_copies_from_entry_wr p.stage lower
  have dest1 : Discv5.Copy.X86_64.destination (firstCopyInput s.rip v) = firstSlot s := by
    simp [Discv5.Copy.X86_64.destination, firstCopyInput, firstCopyReady, firstSlot, Regs.set, v14]
  have dest2 : Discv5.Copy.X86_64.destination (secondCopyInput s.rip a) = secondSlot s := by
    simp [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, secondSlot, Regs.set, a14]
  have reads (k : Nat) (bound : k + 8 ≤ 64) :
      w.mem.readSize .q (tailSP s + BitVec.ofNat 64 k) =
        (findInput s).mem.readSize .q (tailSP s + BitVec.ofNat 64 k) := by
    unfold Mem.readSize
    apply Discv5.IPLAN.X86_64.readN_eq
    intro i hi
    have hi' : i < 8 := by simpa using hi
    have inside : k + i < 64 := by omega
    have stack := p.stackLoan (k + i) inside
    have call := p.stackCall (k + i) inside
    have first := p.stackFirst (k + i) inside
    have second := p.stackSecond (k + i) inside
    apply frame
    · simpa [BitVec.ofNat_add, BitVec.add_assoc] using stack
    · simpa [BitVec.ofNat_add, BitVec.add_assoc] using call
    · simpa [dest1, BitVec.ofNat_add, BitVec.add_assoc] using first
    · simpa [dest2, BitVec.ofNat_add, BitVec.add_assoc] using second
  have stackEq : w.regs.rsp = tailSP s := by simpa [tailSP] using sp
  have tailCode : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      s.rip + BitVec.ofNat 64 n ≠ w.regs.r14 + off + BitVec.ofNat 64 m := by
    simpa [selected] using p.tailCode
  have tailStack : ∀ k < 64, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      w.regs.rsp + BitVec.ofNat 64 k ≠ w.regs.r14 + off + BitVec.ofNat 64 j := by
    simpa [stackEq, selected] using p.tailStack
  have retCan : canonical (w.mem.readSize .q (w.regs.rsp + 56#64)) = true := by
    rw [stackEq, reads 56 (by omega)]
    exact p.returnCanonical
  have keyReads : ∀ src ∈ [w.regs.r12, w.regs.r13], ∀ off ∈ [0#64, 8#64], ∀ j < 8,
      ReadRegion s (src + off + BitVec.ofNat 64 j) := by
    intro src hs off ho j hj
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs ho
    rcases hs with rfl | rfl <;> rcases ho with rfl | rfl
    · apply Or.inr; apply Or.inr; apply Or.inl
      simpa [writeKeyLoan, r12] using Discv5.Bucket.X86_64.offset_in writeValid (i := j) (by simp [writeKeyLoan]; omega)
    · apply Or.inr; apply Or.inr; apply Or.inl
      simpa [writeKeyLoan, r12, BitVec.ofNat_add, BitVec.add_assoc] using Discv5.Bucket.X86_64.offset_in writeValid (i := 8+j) (by simp [writeKeyLoan]; omega)
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      simpa [readKeyLoan, r13] using Discv5.Bucket.X86_64.offset_in readValid (i := j) (by simp [readKeyLoan]; omega)
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      simpa [readKeyLoan, r13, BitVec.ofNat_add, BitVec.add_assoc] using Discv5.Bucket.X86_64.offset_in readValid (i := 8+j) (by simp [readKeyLoan]; omega)
  have clockReads : ∀ j < 8, ReadRegion s (w.regs.r15 + 24#64 + BitVec.ofNat 64 j) := by
    intro j hj
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    simpa [clockLoan, r15] using Discv5.Bucket.X86_64.offset_in clockValid (i := j) (by simpa [clockLoan] using hj)
  have stackReads : ∀ k < 64, ReadRegion s (w.regs.rsp + BitVec.ofNat 64 k) := by
    intro k hk
    exact Or.inr (Or.inl (by simpa [stackEq] using tail_stack_in_whole s lower upper k hk))
  obtain ⟨t, after, finish, pc, finalSP, result, r15', r14', r13', r12', rbp', rbx', live, tailFrame, tailBound, tailReads⟩ :=
    tail_exit_wr (selected_address_bounds s p.stage.tableNonzero p.stage.tableValid).2 selected keyReads clockReads stackReads cw p.stage.code.away tailCode tailStack retCan
  refine ⟨t, before ++ after, start.append finish, ?_, ?_, result.trans selected, ?_⟩
  · simpa [stackEq, reads 56 (by omega), p.returnStop] using pc
  · simpa [stackEq] using finalSP
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, live, ?_⟩
    · simpa [stackEq, reads 8 (by omega)] using r15'
    · simpa [stackEq, reads 16 (by omega)] using r14'
    · simpa [stackEq, reads 24 (by omega)] using r13'
    · simpa [stackEq, reads 32 (by omega)] using r12'
    · simpa [stackEq, reads 40 (by omega)] using rbp'
    · simpa [stackEq, reads 48 (by omega)] using rbx'

    · constructor
      · intro e member
        rcases List.mem_append.mp member with first | last
        · exact bound e first
        · exact tailBound e last
      · intro e member
        rcases List.mem_append.mp member with first | last
        · exact startReads e first
        · exact tailReads e last

end Discv5.SessionPut.X86_64
