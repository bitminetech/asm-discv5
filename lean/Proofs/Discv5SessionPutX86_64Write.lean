import Proofs.Discv5SessionPutX86_64CopyPrepare
import Proofs.Discv5SessionPutX86_64Marker
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem load_word_at {base stop : Address} {s : Cpu} {i j : Site}
    (cursor : Cursor base i s) (away : s.rip ≠ stop) (src : GPR) (off : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg .rax) (.mem (relative src off)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get src + off)), rip := sitePC base j}
    Replay base stop s [⟨s.rip, len, some (s.regs.get src + off, 8), none⟩] t ∧ Cursor base j t := by
  dsimp only
  have effect : step ⟨.mov .q (.reg .rax) (.mem (relative src off)), len⟩ s =
      {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get src + off)), rip := sitePC base j} := by
    rw [step_mov_reg_mem .q .rax _ cursor.live rfl, cursor.here]
    simp [relative, Ea.addr, Ea.offset, Value.writeView_q, sitePC, BitVec.add_assoc, next]
    simpa using next
  have fetched := fetch_site base s i cursor.loaded cursor.here
  rw [op] at fetched
  constructor
  · have seen : observe s ⟨.mov .q (.reg .rax) (.mem (relative src off)), len⟩ =
        ⟨s.rip, len, some (s.regs.get src + off, 8), none⟩ := by
      simp [observe, relative, Ea.addr, Ea.offset]
    rw [← seen, ← effect]
    exact .next cursor.live away fetched (.done _)
  · exact ⟨rfl, cursor.live, cursor.loaded⟩

theorem store_word_at {base stop : Address} {s : Cpu} {i j : Site}
    (cursor : Cursor base i s) (away : s.rip ≠ stop) (dst : GPR) (off : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.mem (relative dst off)) (.reg .rax), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (image : ImageLoaded base (s.mem.writeSize .q (s.regs.get dst + off) s.regs.rax)) :
    let t := {s with mem := s.mem.writeSize .q (s.regs.get dst + off) s.regs.rax, rip := sitePC base j}
    Replay base stop s [⟨s.rip, len, none, some (s.regs.get dst + off, 8)⟩] t ∧ Cursor base j t := by
  dsimp only
  have effect : step ⟨.mov .q (.mem (relative dst off)) (.reg .rax), len⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get dst + off) s.regs.rax, rip := sitePC base j} := by
    rw [step_mov_mem_reg .q _ .rax cursor.live rfl, cursor.here]
    simp [relative, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Value.trunc_q, sitePC, BitVec.add_assoc, next]
    simpa using next
  have fetched := fetch_site base s i cursor.loaded cursor.here
  rw [op] at fetched
  constructor
  · have seen : observe s ⟨.mov .q (.mem (relative dst off)) (.reg .rax), len⟩ =
        ⟨s.rip, len, none, some (s.regs.get dst + off, 8)⟩ := by
      simp [observe, relative, Ea.addr, Ea.offset]
    rw [← seen, ← effect]
    exact .next cursor.live away fetched (.done _)
  · exact ⟨rfl, cursor.live, image⟩

theorem image_after_word {base address : Address} {mem : Mem} (value : Address)
    (loaded : ImageLoaded base mem)
    (apart : ∀ i < Image.x86_64.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ address + BitVec.ofNat 64 j) :
    ImageLoaded base (mem.writeSize .q address value) := by
  change memoryImage base _ = Image.x86_64
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i inside
  rw [Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  exact apart i (by simpa using inside)


def afterKeyLoad (base : Address) (j : Site) (src : GPR) (off : Address) (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get src + off)), rip := sitePC base j}

def afterKeyWord (base : Address) (j : Site) (src : GPR) (srcOff dstOff : Address) (s : Cpu) : Cpu :=
  {(afterKeyLoad base j src srcOff s) with
    mem := s.mem.writeSize .q (s.regs.r14 + dstOff) (s.mem.readSize .q (s.regs.get src + srcOff)),
    rip := sitePC base j}

theorem key_word {base stop : Address} {s : Cpu} {i j k : Site}
    (cursor : Cursor base i s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (src : GPR) (srcOff dstOff : Address) (loadLen storeLen : Nat)
    (loadOp : instructionAt i = ⟨.mov .q (.reg .rax) (.mem (relative src srcOff)), loadLen⟩)
    (loadNext : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 loadLen = BitVec.ofNat 64 offsets[j.val]!)
    (storeOp : instructionAt j = ⟨.mov .q (.mem (relative .r14 dstOff)) (.reg .rax), storeLen⟩)
    (storeNext : BitVec.ofNat 64 offsets[j.val]! + BitVec.ofNat 64 storeLen = BitVec.ofNat 64 offsets[k.val]!)
    (apart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + dstOff + BitVec.ofNat 64 m) :
    ∃ t events, Replay base stop s events t ∧ Cursor base k t ∧
      t.mem = s.mem.writeSize .q (s.regs.r14 + dstOff) (s.mem.readSize .q (s.regs.get src + srcOff)) ∧
      t.regs = s.regs.set .rax (s.mem.readSize .q (s.regs.get src + srcOff)) := by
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
  refine ⟨t, _, first.1.append second.1, second.2, ?_, ?_⟩
  all_goals simp [t, a, afterKeyLoad, Regs.get, Regs.set]


theorem four_key_words {base stop : Address} {s : Cpu}
    (cursor : Cursor base (37 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (apart : ∀ off ∈ [72#64, 80#64, 88#64, 96#64], ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m) :
    ∃ (a b c t : Cpu) (events : List Access), Replay base stop s events t ∧ Cursor base (45 : Site) t ∧
      a.mem = s.mem.writeSize .q (s.regs.r14 + 72#64) (s.mem.readSize .q (s.regs.r12 + 0#64)) ∧
      b.mem = a.mem.writeSize .q (s.regs.r14 + 80#64) (a.mem.readSize .q (s.regs.r12 + 8#64)) ∧
      c.mem = b.mem.writeSize .q (s.regs.r14 + 88#64) (b.mem.readSize .q (s.regs.r13 + 0#64)) ∧
      t.mem = c.mem.writeSize .q (s.regs.r14 + 96#64) (c.mem.readSize .q (s.regs.r13 + 8#64)) ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ LoopKept s t := by
  obtain ⟨a, ea, ra, ca, ma, ga⟩ := key_word (j := 38) (k := 39) cursor away
    .r12 0 72 4 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (apart 72 (by simp))
  have ka : LoopKept s a := by simp [LoopKept, ga, Regs.set]
  have ar : a.regs.r14 = s.regs.r14 ∧ a.regs.r12 = s.regs.r12 ∧ a.regs.r13 = s.regs.r13 := by
    simp [ga, Regs.set]
  have apartB : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ a.regs.r14 + 80#64 + BitVec.ofNat 64 m := by
    simpa [ar.1] using apart 80 (by simp)
  obtain ⟨b, eb, rb, cb, mb, gb⟩ := key_word (j := 40) (k := 41) ca away
    .r12 8 80 5 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) apartB
  have kb : LoopKept a b := by simp [LoopKept, gb, Regs.set]
  have br : b.regs.r14 = s.regs.r14 ∧ b.regs.r12 = s.regs.r12 ∧ b.regs.r13 = s.regs.r13 := by
    simp [gb, Regs.set, ar.1, ar.2.1, ar.2.2]
  have apartC : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ b.regs.r14 + 88#64 + BitVec.ofNat 64 m := by
    simpa [br.1] using apart 88 (by simp)
  obtain ⟨c, ec, rc, cc, mc, gc⟩ := key_word (j := 42) (k := 43) cb away
    .r13 0 88 4 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) apartC
  have kc : LoopKept b c := by simp [LoopKept, gc, Regs.set]
  have cr : c.regs.r14 = s.regs.r14 ∧ c.regs.r12 = s.regs.r12 ∧ c.regs.r13 = s.regs.r13 := by
    simp [gc, Regs.set, br.1, br.2.1, br.2.2]
  have apartD : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ c.regs.r14 + 96#64 + BitVec.ofNat 64 m := by
    simpa [cr.1] using apart 96 (by simp)
  obtain ⟨t, et, rt, ct, mt, gt⟩ := key_word (j := 44) (k := 45) cc away
    .r13 8 96 4 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) apartD
  have kt : LoopKept c t := by simp [LoopKept, gt, Regs.set]
  refine ⟨a, b, c, t, ((ea ++ eb) ++ ec) ++ et, ((ra.append rb).append rc).append rt, ct, ?_⟩
  simp only [Regs.get] at ma mb mc mt
  refine ⟨ma, ?_, ?_, ?_, ?_⟩
  · simpa [ar.1, ar.2.1] using mb
  · simpa [br.1, br.2.2] using mc
  · simpa [cr.1, cr.2.2] using mt
  · exact ⟨by simp [gt, Regs.set, cr.1], by simp [gt, Regs.set, cr.2.1],
      by simp [gt, Regs.set, cr.2.2], ((ka.trans kb).trans kc).trans kt⟩


theorem zero_counter {base stop : Address} {s : Cpu}
    (cursor : Cursor base (45 : Site) s) (away : s.rip ≠ stop)
    (apart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + 104#64 + BitVec.ofNat 64 m) :
    ∃ t events, Replay base stop s events t ∧ Cursor base (46 : Site) t ∧
      t.mem = s.mem.writeSize .q (s.regs.r14 + 104#64) 0 ∧ t.regs = s.regs := by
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
  exact ⟨t, _, run, ⟨rfl, cursor.live, image⟩, rfl, rfl⟩


theorem write_marker {base stop : Address} {s : Cpu}
    (cursor : Cursor base (46 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (apart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + 64#64 + BitVec.ofNat 64 m) :
    ∃ t events, Replay base stop s events t ∧ Cursor base (50 : Site) t ∧
      t.mem = s.mem.writeSize .q (s.regs.r14 + 64#64)
        (Discv5.SessionPut.saturatedMarker (s.mem.readSize .q (s.regs.r15 + 24#64))) ∧
      t.regs.r14 = s.regs.r14 ∧ LoopKept s t := by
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
  refine ⟨t, _, (first.1.append arith.1).append last.1, last.2, ?_, ?_, ?_⟩
  · simp [t, Regs.get, facts.2.1, facts.2.2.2, arith.2, a, Regs.set]
  · simpa [t] using facts.2.2.2
  · simpa [t, LoopKept] using keepb


theorem write_tail {base stop : Address} {s : Cpu}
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
      t.regs.r14 = s.regs.r14 ∧ LoopKept s t := by
  have keysApart : ∀ off ∈ [72#64, 80#64, 88#64, 96#64], ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m := by
    intro off member
    apply apart off
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨a, b, c, d, e, keys, cd, ma, mb, mc, md, dr, d12, d13, dk⟩ :=
    four_key_words cursor away keysApart
  have counterApart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ d.regs.r14 + 104#64 + BitVec.ofNat 64 m := by
    simpa [dr] using apart 104 (by simp)
  obtain ⟨z, f, counter, cz, mz, gz⟩ := zero_counter cd (by rw [cd.here]; exact away 45) counterApart
  have zr : z.regs.r14 = s.regs.r14 := by simp [gz, dr]
  have zk : LoopKept d z := by simp [LoopKept, gz]
  have markerApart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ z.regs.r14 + 64#64 + BitVec.ofNat 64 m := by
    simpa [zr] using apart 64 (by simp)
  obtain ⟨t, g, marker, ct, mt, tr, tk⟩ := write_marker cz away markerApart
  refine ⟨a, b, c, d, z, t, (e ++ f) ++ g, (keys.append counter).append marker, ct,
    ma, mb, mc, md, ?_, ?_, tr.trans zr, (dk.trans zk).trans tk⟩
  · simpa [dr] using mz
  · have r15 : z.regs.r15 = s.regs.r15 := by
      calc
        z.regs.r15 = d.regs.r15 := congrArg (fun r : Regs => r.r15) gz
        _ = s.regs.r15 := dk.2.2.2.2.1
    rw [mt, zr, r15]


theorem tail_frame {s a b c d z t : Cpu}
    (ma : a.mem = s.mem.writeSize .q (s.regs.r14 + 72#64) (s.mem.readSize .q (s.regs.r12 + 0#64)))
    (mb : b.mem = a.mem.writeSize .q (s.regs.r14 + 80#64) (a.mem.readSize .q (s.regs.r12 + 8#64)))
    (mc : c.mem = b.mem.writeSize .q (s.regs.r14 + 88#64) (b.mem.readSize .q (s.regs.r13 + 0#64)))
    (md : d.mem = c.mem.writeSize .q (s.regs.r14 + 96#64) (c.mem.readSize .q (s.regs.r13 + 8#64)))
    (mz : z.mem = d.mem.writeSize .q (s.regs.r14 + 104#64) 0)
    (mt : t.mem = z.mem.writeSize .q (s.regs.r14 + 64#64)
      (Discv5.SessionPut.saturatedMarker (z.mem.readSize .q (s.regs.r15 + 24#64))))
    (q : Address) (apart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ i < 8, q ≠ s.regs.r14 + off + BitVec.ofNat 64 i) : t.mem.read q = s.mem.read q := by
  have w64 := Discv5.Bucket.X86_64.writeN_outside z.mem (s.regs.r14 + 64#64) q
    (Discv5.SessionPut.saturatedMarker (z.mem.readSize .q (s.regs.r15 + 24#64))) 8 (apart 64 (by simp))
  have w104 := Discv5.Bucket.X86_64.writeN_outside d.mem (s.regs.r14 + 104#64) q 0 8 (apart 104 (by simp))
  have w96 := Discv5.Bucket.X86_64.writeN_outside c.mem (s.regs.r14 + 96#64) q
    (c.mem.readSize .q (s.regs.r13 + 8#64)) 8 (apart 96 (by simp))
  have w88 := Discv5.Bucket.X86_64.writeN_outside b.mem (s.regs.r14 + 88#64) q
    (b.mem.readSize .q (s.regs.r13 + 0#64)) 8 (apart 88 (by simp))
  have w80 := Discv5.Bucket.X86_64.writeN_outside a.mem (s.regs.r14 + 80#64) q
    (a.mem.readSize .q (s.regs.r12 + 8#64)) 8 (apart 80 (by simp))
  have w72 := Discv5.Bucket.X86_64.writeN_outside s.mem (s.regs.r14 + 72#64) q
    (s.mem.readSize .q (s.regs.r12 + 0#64)) 8 (apart 72 (by simp))
  calc
    t.mem.read q = z.mem.read q := by simpa [mt, Mem.writeSize, Size.bytes] using w64
    _ = d.mem.read q := by simpa [mz, Mem.writeSize, Size.bytes] using w104
    _ = c.mem.read q := by simpa [md, Mem.writeSize, Size.bytes] using w96
    _ = b.mem.read q := by simpa [mc, Mem.writeSize, Size.bytes] using w88
    _ = a.mem.read q := by simpa [mb, Mem.writeSize, Size.bytes] using w80
    _ = s.mem.read q := by simpa [ma, Mem.writeSize, Size.bytes] using w72


theorem word_read_after_store (mem : Mem) (source dest value : Address)
    (apart : ∀ i < 8, ∀ j < 8, source + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j) :
    (mem.writeSize .q dest value).readSize .q source = mem.readSize .q source := by
  unfold Mem.readSize
  apply Discv5.IPLAN.X86_64.readN_eq
  intro i hi
  have hi' : i < 8 := by simpa using hi
  simpa [Mem.writeSize, Size.bytes] using
    Discv5.Bucket.X86_64.writeN_outside mem dest (source + BitVec.ofNat 64 i) value 8 (apart i hi')

end Discv5.SessionPut.X86_64
