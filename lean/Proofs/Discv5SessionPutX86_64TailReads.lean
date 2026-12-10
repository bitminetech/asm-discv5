import Proofs.Discv5SessionPutX86_64TailWriteTrace
import Proofs.Discv5SessionPutX86_64CopyReads
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem key_word_wr {base stop : Address} {s : Cpu} {i j k : Site}
    {orig : Cpu} (valid : (outputSlot orig).Valid) (chosen : s.regs.r14 = selectedAddress orig)
    (cursor : Cursor base i s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (src : GPR) (srcOff dstOff : Address) (loadLen storeLen : Nat)
    (readSource : ∀ j < 8, ReadRegion orig (s.regs.get src + srcOff + BitVec.ofNat 64 j))
    (offset : dstOff ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64])
    (loadOp : instructionAt i = ⟨.mov .q (.reg .rax) (.mem (relative src srcOff)), loadLen⟩)
    (loadNext : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 loadLen = BitVec.ofNat 64 offsets[j.val]!)
    (storeOp : instructionAt j = ⟨.mov .q (.mem (relative .r14 dstOff)) (.reg .rax), storeLen⟩)
    (storeNext : BitVec.ofNat 64 offsets[j.val]! + BitVec.ofNat 64 storeLen = BitVec.ofNat 64 offsets[k.val]!)
    (apart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + dstOff + BitVec.ofNat 64 m) :
    ∃ t events, Replay base stop s events t ∧ Cursor base k t ∧
      t.mem = s.mem.writeSize .q (s.regs.r14 + dstOff) (s.mem.readSize .q (s.regs.get src + srcOff)) ∧
      t.regs = s.regs.set .rax (s.mem.readSize .q (s.regs.get src + srcOff)) ∧
      (∀ e ∈ events, WriteBound orig e) ∧ (∀ e ∈ events, ReadBound orig e) := by
  let a := afterKeyLoad base j src srcOff s
  have first := load_word_at cursor (by rw [cursor.here]; exact away i) src srcOff loadLen loadOp loadNext
  change Replay base stop s _ a ∧ Cursor base j a at first
  have preserved : ImageLoaded base (a.mem.writeSize .q (a.regs.get .r14 + dstOff) a.regs.rax) := by
    apply image_after_word _ first.2.loaded
    simpa [a, afterKeyLoad, Regs.get, Regs.set] using apart
  have second := store_word_at first.2 (by rw [first.2.here]; exact away j)
    .r14 dstOff storeLen storeOp storeNext preserved
  let t : Cpu := {a with mem := a.mem.writeSize .q (a.regs.get .r14 + dstOff) a.regs.rax, rip := sitePC base k}
  change Replay base stop a _ t ∧ Cursor base k t at second
  refine ⟨t, _, first.1.append second.1, second.2, ?_, ?_, ?_⟩
  · simp [t, a, afterKeyLoad, Regs.get, Regs.set]
  · simp [t, a, afterKeyLoad, Regs.get, Regs.set]
  · constructor
    · intro e member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with rfl | rfl
      · intro p n write; cases write
      · simpa [a, afterKeyLoad, Regs.get, Regs.set, chosen] using tail_event_bound orig valid a.rip storeLen dstOff offset
    · intro e member p n read j hj
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with rfl | rfl
      · cases read; exact readSource j hj
      · cases read


theorem zero_counter_wr {base stop : Address} {s : Cpu}
    {orig : Cpu} (valid : (outputSlot orig).Valid) (chosen : s.regs.r14 = selectedAddress orig)
    (cursor : Cursor base (45 : Site) s) (away : s.rip ≠ stop)
    (apart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + 104#64 + BitVec.ofNat 64 m) :
    ∃ t events, Replay base stop s events t ∧ Cursor base (46 : Site) t ∧
      t.mem = s.mem.writeSize .q (s.regs.r14 + 104#64) 0 ∧ t.regs = s.regs ∧ (∀ e ∈ events, WriteBound orig e) ∧ (∀ e ∈ events, ReadBound orig e) := by
  let t : Cpu := {s with
    mem := s.mem.writeSize .q (s.regs.r14 + 104#64) 0
    rip := sitePC base (46 : Site)}
  have effect : step ⟨.mov .q (.mem (relative .r14 104)) (.imm 0), 8⟩ s = t := by
    simp [step, cursor.live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, relative, Ea.addr, Ea.offset, Regs.get,
      Value.trunc_q, cursor.here, t, sitePC, offsets, BitVec.add_assoc]
    rfl
  have op : instructionAt (45 : Site) = ⟨.mov .q (.mem (relative .r14 104)) (.imm 0), 8⟩ := by decide +kernel
  have fetched := fetch_site base s 45 cursor.loaded cursor.here
  rw [op] at fetched
  have run : Replay base stop s [observe s ⟨.mov .q (.mem (relative .r14 104)) (.imm 0), 8⟩] t := by
    rw [← effect]
    exact .next cursor.live away fetched (.done _)
  have image := image_after_word 0 cursor.loaded apart
  refine ⟨t, _, run, ⟨rfl, cursor.live, image⟩, rfl, rfl, ?_⟩
  constructor
  · intro e member
    simp only [List.mem_singleton] at member
    subst e
    simpa [observe, relative, Ea.addr, Ea.offset, Regs.get, chosen] using
      tail_event_bound orig valid s.rip 8 104 (by simp)
  · intro e member p n read j hj
    simp only [List.mem_singleton] at member
    subst e
    simp [observe] at read


theorem write_marker_wr {base stop : Address} {s : Cpu}
    {orig : Cpu} (valid : (outputSlot orig).Valid) (chosen : s.regs.r14 = selectedAddress orig)
    (readClock : ∀ j < 8, ReadRegion orig (s.regs.r15 + 24#64 + BitVec.ofNat 64 j))
    (cursor : Cursor base (46 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (apart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + 64#64 + BitVec.ofNat 64 m) :
    ∃ t events, Replay base stop s events t ∧ Cursor base (50 : Site) t ∧
      t.mem = s.mem.writeSize .q (s.regs.r14 + 64#64)
        (Discv5.SessionPut.saturatedMarker (s.mem.readSize .q (s.regs.r15 + 24#64))) ∧
      t.regs.r14 = s.regs.r14 ∧ LoopKept s t ∧ (∀ e ∈ events, WriteBound orig e) ∧ (∀ e ∈ events, ReadBound orig e) := by
  let a : Cpu := {s with
    regs := s.regs.set .rax (s.mem.readSize .q (s.regs.r15 + 24#64))
    rip := sitePC base (47 : Site)}
  have first := load_word_at (j := 47) cursor (by rw [cursor.here]; exact away 46)
    .r15 24 4 (by decide +kernel) (by decide +kernel)
  change Replay base stop s _ a ∧ Cursor base 47 a at first
  let mid := step ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ a
  let b := step ⟨.bin .sbb .q (.reg .rax) (.imm 0), 4⟩ mid
  have arith := marker_replay first.2.loaded first.2.live first.2.here
    (by rw [first.2.here]; exact away 47)
    (by rw [first.2.here]; simp only [sitePC, offsets, BitVec.add_assoc]; exact away 48)
  change Replay base stop a _ b ∧ b.regs.rax = Discv5.SessionPut.saturatedMarker a.regs.rax at arith
  have midEffect := Discv5.Bucket.X86_64.immediate_add a .rax 1 4 first.2.live
  have midLive : mid.ms = none := by simpa [mid, midEffect, Cpu.setRip, Cpu.setReg, Cpu.setFlags] using first.2.live
  have bEffect := step_sbb_reg_op (len := 4) .q .rax false (.imm 0) midLive (by decide)
  have facts : b.rip = sitePC base (49 : Site) ∧ b.mem = s.mem ∧ b.ms = none ∧
      b.regs.r14 = s.regs.r14 := by
    simp [b, bEffect, mid, midEffect, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg,
      Cpu.readOperand, Regs.get, Regs.set, Value.writeView_q, first.2.here,
      sitePC, offsets, BitVec.add_assoc, cursor.live]
    rfl
  have keepb : LoopKept s b := by
    simp [LoopKept, b, bEffect, mid, midEffect, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
      Cpu.getReg, Cpu.readOperand, Regs.get, Regs.set, Value.writeView_q]
  have cb : Cursor base (49 : Site) b :=
    ⟨facts.1, facts.2.2.1, by simpa [facts.2.1] using cursor.loaded⟩
  have image : ImageLoaded base (b.mem.writeSize .q (b.regs.get .r14 + 64#64) b.regs.rax) := by
    apply image_after_word _ cb.loaded
    simpa [Regs.get, facts.2.2.2] using apart
  have last := store_word_at (j := 50) cb (by rw [cb.here]; exact away 49)
    .r14 64 4 (by decide +kernel) (by decide +kernel) image
  let t : Cpu := {b with
    mem := b.mem.writeSize .q (b.regs.get .r14 + 64#64) b.regs.rax
    rip := sitePC base (50 : Site)}
  change Replay base stop b _ t ∧ Cursor base 50 t at last
  refine ⟨t, _, (first.1.append arith.1).append last.1, last.2, ?_, ?_, ?_, ?_⟩
  · simp [t, Regs.get, facts.2.1, facts.2.2.2, arith.2, a, Regs.set]
  · simpa [t] using facts.2.2.2
  · simpa [t, LoopKept] using keepb

  · constructor
    · intro e member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with ((rfl | rfl | rfl) | rfl)
      · intro p n write; cases write
      · intro p n write; cases write
      · intro p n write; cases write
      · simpa [Regs.get, facts.2.2.2, chosen] using tail_event_bound orig valid b.rip 4 64 (by simp)
    · intro e member p n read j hj
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with ((rfl | rfl | rfl) | rfl)
      · cases read; simpa [Regs.get] using readClock j hj
      · cases read
      · cases read
      · cases read



theorem four_key_words_wr {base stop : Address} {s : Cpu}
    {orig : Cpu} (valid : (outputSlot orig).Valid) (chosen : s.regs.r14 = selectedAddress orig)
    (readKeys : ∀ src ∈ [s.regs.r12, s.regs.r13], ∀ off ∈ [0#64, 8#64], ∀ j < 8,
      ReadRegion orig (src + off + BitVec.ofNat 64 j))
    (cursor : Cursor base (37 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (apart : ∀ off ∈ [72#64, 80#64, 88#64, 96#64], ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m) :
    ∃ (a b c t : Cpu) (events : List Access), Replay base stop s events t ∧ Cursor base (45 : Site) t ∧
      a.mem = s.mem.writeSize .q (s.regs.r14 + 72#64) (s.mem.readSize .q (s.regs.r12 + 0#64)) ∧
      b.mem = a.mem.writeSize .q (s.regs.r14 + 80#64) (a.mem.readSize .q (s.regs.r12 + 8#64)) ∧
      c.mem = b.mem.writeSize .q (s.regs.r14 + 88#64) (b.mem.readSize .q (s.regs.r13 + 0#64)) ∧
      t.mem = c.mem.writeSize .q (s.regs.r14 + 96#64) (c.mem.readSize .q (s.regs.r13 + 8#64)) ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ LoopKept s t ∧ (∀ e ∈ events, WriteBound orig e) ∧ (∀ e ∈ events, ReadBound orig e) := by
  obtain ⟨a, ea, ra, ca, ma, ga, ba, raRead⟩ := key_word_wr valid chosen (j := 38) (k := 39) cursor away
    .r12 0 72 4 4 (by simpa [Regs.get] using readKeys s.regs.r12 (by simp) 0 (by simp)) (by simp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (apart 72 (by simp))
  have ka : LoopKept s a := by simp [LoopKept, ga, Regs.set]
  have ar : a.regs.r14 = s.regs.r14 ∧ a.regs.r12 = s.regs.r12 ∧ a.regs.r13 = s.regs.r13 := by
    simp [ga, Regs.set]
  have apartB : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ a.regs.r14 + 80#64 + BitVec.ofNat 64 m := by
    simpa [ar.1] using apart 80 (by simp)
  obtain ⟨b, eb, rb, cb, mb, gb, bb, rbRead⟩ := key_word_wr valid (ar.1.trans chosen) (j := 40) (k := 41) ca away
    .r12 8 80 5 4 (by simpa [Regs.get, ar.2.1] using readKeys s.regs.r12 (by simp) 8 (by simp)) (by simp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) apartB
  have kb : LoopKept a b := by simp [LoopKept, gb, Regs.set]
  have br : b.regs.r14 = s.regs.r14 ∧ b.regs.r12 = s.regs.r12 ∧ b.regs.r13 = s.regs.r13 := by
    simp [gb, Regs.set, ar.1, ar.2.1, ar.2.2]
  have apartC : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ b.regs.r14 + 88#64 + BitVec.ofNat 64 m := by
    simpa [br.1] using apart 88 (by simp)
  obtain ⟨c, ec, rc, cc, mc, gc, bc, rcRead⟩ := key_word_wr valid (br.1.trans chosen) (j := 42) (k := 43) cb away
    .r13 0 88 4 4 (by simpa [Regs.get, br.2.2] using readKeys s.regs.r13 (by simp) 0 (by simp)) (by simp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) apartC
  have kc : LoopKept b c := by simp [LoopKept, gc, Regs.set]
  have cr : c.regs.r14 = s.regs.r14 ∧ c.regs.r12 = s.regs.r12 ∧ c.regs.r13 = s.regs.r13 := by
    simp [gc, Regs.set, br.1, br.2.1, br.2.2]
  have apartD : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ c.regs.r14 + 96#64 + BitVec.ofNat 64 m := by
    simpa [cr.1] using apart 96 (by simp)
  obtain ⟨t, et, rt, ct, mt, gt, bd, rtRead⟩ := key_word_wr valid (cr.1.trans chosen) (j := 44) (k := 45) cc away
    .r13 8 96 4 4 (by simpa [Regs.get, cr.2.2] using readKeys s.regs.r13 (by simp) 8 (by simp)) (by simp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) apartD
  have kt : LoopKept c t := by simp [LoopKept, gt, Regs.set]
  refine ⟨a, b, c, t, ((ea ++ eb) ++ ec) ++ et, ((ra.append rb).append rc).append rt, ct, ?_⟩
  simp only [Regs.get] at ma mb mc mt
  refine ⟨ma, ?_, ?_, ?_, ?_⟩
  · simpa [ar.1, ar.2.1] using mb
  · simpa [br.1, br.2.2] using mc
  · simpa [cr.1, cr.2.2] using mt
  · refine ⟨by simp [gt, Regs.set, cr.1], by simp [gt, Regs.set, cr.2.1],
      by simp [gt, Regs.set, cr.2.2], ((ka.trans kb).trans kc).trans kt, ?_⟩
    constructor
    · intro e member
      simp only [List.mem_append] at member
      rcases member with ((a | b) | c) | d
      · exact ba e a
      · exact bb e b
      · exact bc e c
      · exact bd e d
    · intro e member
      simp only [List.mem_append] at member
      rcases member with ((a | b) | c) | d
      · exact raRead e a
      · exact rbRead e b
      · exact rcRead e c
      · exact rtRead e d


theorem write_tail_wr {base stop : Address} {s : Cpu}
    {orig : Cpu} (valid : (outputSlot orig).Valid) (chosen : s.regs.r14 = selectedAddress orig)
    (readKeys : ∀ src ∈ [s.regs.r12, s.regs.r13], ∀ off ∈ [0#64, 8#64], ∀ j < 8,
      ReadRegion orig (src + off + BitVec.ofNat 64 j))
    (readClock : ∀ j < 8, ReadRegion orig (s.regs.r15 + 24#64 + BitVec.ofNat 64 j))
    (cursor : Cursor base (37 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (apart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m) :
    ∃ (a b c d z t : Cpu) (events : List Access), Replay base stop s events t ∧ Cursor base (50 : Site) t ∧
      a.mem = s.mem.writeSize .q (s.regs.r14 + 72#64) (s.mem.readSize .q (s.regs.r12 + 0#64)) ∧
      b.mem = a.mem.writeSize .q (s.regs.r14 + 80#64) (a.mem.readSize .q (s.regs.r12 + 8#64)) ∧
      c.mem = b.mem.writeSize .q (s.regs.r14 + 88#64) (b.mem.readSize .q (s.regs.r13 + 0#64)) ∧
      d.mem = c.mem.writeSize .q (s.regs.r14 + 96#64) (c.mem.readSize .q (s.regs.r13 + 8#64)) ∧
      z.mem = d.mem.writeSize .q (s.regs.r14 + 104#64) 0 ∧
      t.mem = z.mem.writeSize .q (s.regs.r14 + 64#64)
        (Discv5.SessionPut.saturatedMarker (z.mem.readSize .q (s.regs.r15 + 24#64))) ∧
      t.regs.r14 = s.regs.r14 ∧ LoopKept s t ∧ (∀ e ∈ events, WriteBound orig e) ∧ (∀ e ∈ events, ReadBound orig e) := by
  have keysApart : ∀ off ∈ [72#64, 80#64, 88#64, 96#64], ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m := by
    intro off member
    apply apart off
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨a, b, c, d, e, keys, cd, ma, mb, mc, md, dr, d12, d13, dk, boundE, readE⟩ :=
    four_key_words_wr valid chosen readKeys cursor away keysApart
  have counterApart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ d.regs.r14 + 104#64 + BitVec.ofNat 64 m := by
    simpa [dr] using apart 104 (by simp)
  obtain ⟨z, f, counter, cz, mz, gz, boundF, readF⟩ := zero_counter_wr valid (dr.trans chosen) cd (by rw [cd.here]; exact away 45) counterApart
  have zr : z.regs.r14 = s.regs.r14 := by simp [gz, dr]
  have zk : LoopKept d z := by simp [LoopKept, gz]
  have markerApart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ z.regs.r14 + 64#64 + BitVec.ofNat 64 m := by
    simpa [zr] using apart 64 (by simp)
  obtain ⟨t, g, marker, ct, mt, tr, tk, boundG, readG⟩ := write_marker_wr valid (zr.trans chosen) (by simpa [gz, dk.2.2.2.2.1] using readClock) cz away markerApart
  refine ⟨a, b, c, d, z, t, (e ++ f) ++ g, (keys.append counter).append marker, ct,
    ma, mb, mc, md, ?_, ?_, tr.trans zr, (dk.trans zk).trans tk, ?_⟩
  · simpa [dr] using mz
  · have r15 : z.regs.r15 = s.regs.r15 := by
      calc
        z.regs.r15 = d.regs.r15 := congrArg (fun r : Regs => r.r15) gz
        _ = s.regs.r15 := dk.2.2.2.2.1
    rw [mt, zr, r15]

  · constructor
    · intro e member
      simp only [List.mem_append] at member
      rcases member with (a | b) | c
      · exact boundE e a
      · exact boundF e b
      · exact boundG e c
    · intro e member
      simp only [List.mem_append] at member
      rcases member with (a | b) | c
      · exact readE e a
      · exact readF e b
      · exact readG e c

end Discv5.SessionPut.X86_64
